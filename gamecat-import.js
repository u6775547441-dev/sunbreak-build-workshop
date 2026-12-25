'use strict';
// Convert the documented text/JSON interchange fields into workshop records.
(function(root){
  const norm=x=>String(x??'').normalize('NFKC').replace(/[\s・·【】\[\]()（）]/g,'').toLowerCase();
  const integer=(x,field,blank=false)=>{
    if(blank&&typeof x==='string'&&!x.trim())return 0;
    if(typeof x==='string'&&/^[+-]?\d+$/.test(x.trim()))x=Number(x);
    if(!Number.isSafeInteger(x))throw Error(field+'不是整数');
    return x;
  };
  const signature=(a,kind)=>JSON.stringify([kind==='armor'?a.baseId:'',a.slots.slice().sort((a,b)=>b-a),Object.entries(a.skills).sort(([a],[b])=>a.localeCompare(b)),kind==='armor'?a.defense:0,kind==='armor'?a.res:[]]);
  function parse(text,kind,db,existing=[],gender='MaleOnly'){
    if(!['armor','talisman'].includes(kind))throw Error('请选择记录类型');
    text=String(text).replace(/^\uFEFF/,'').trim();
    if(!text)throw Error('请先粘贴或选择导出文件');
    if(/[\u0000-\u0008\u000B\u000C\u000E-\u001F\uFFFD]/.test(text)||/%[0-9a-f]{2}/i.test(text))throw Error('文件编码异常，请在游猫网直接复制导出文本或重新下载原始文件');
    const json=text[0]==='[';
    let rows;
    if(json){try{rows=JSON.parse(text)}catch{throw Error('JSON 格式有误')}if(!Array.isArray(rows))throw Error('需要 JSON 数组'); rows=rows.map((x,i)=>({x,i:i+1}));}
    else rows=text.split(/\r?\n/).map((x,i)=>({x:x.trim(),i:i+1})).filter(r=>r.x);
    if(rows.length>20000)throw Error('单次最多导入 20000 条，请分批操作');
    const skillNames=new Map(db.skills.map(s=>[norm(s.name),s]));
    const armorNames=new Map();
    for(const a of db.armor){const key=norm(a.name);if(!armorNames.has(key))armorNames.set(key,[]);armorNames.get(key).push(a)}
    const aliases={'鸣神之足真':'鸣神之足','风卷之足真':'风卷之足'};
    function baseFor(name){
      let k=norm(name);k=aliases[k]||k;
      let list=armorNames.get(k)||[];
      if(list.length===1)return list[0];
      let allowed=list.filter(a=>a.gender==='Both'||a.gender===gender);
      if(allowed.length===1)return allowed[0];
      throw Error((list.length?'同名防具无法唯一匹配：':'未找到防具：')+name);
    }
    function skillFor(name){let s=skillNames.get(norm(name));if(!s)throw Error('未找到技能：'+name);return s}
    function changes(pairs,base,armor){
      if(!Array.isArray(pairs))throw Error('技能列表无效');
      let out={...base},ds={};
      for(let pair of pairs){
        if(!pair||typeof pair!=='object')throw Error('技能条目无效');
        let name=pair.name_zh;
        if(name==null||!String(name).trim()){
          if(armor&&integer(pair.level??0,'技能等级',true)!==0)throw Error('技能名称缺失');
          continue;
        }
        let s=skillFor(name),n=integer(pair.level,'技能等级',true);
        if(!armor&&n<0)throw Error('护石技能等级不能为负');
        ds[s.id]=(ds[s.id]||0)+n;
      }
      for(let [id,n] of Object.entries(ds)){
        let value=(out[id]||0)+n, max=db.skills.find(s=>String(s.id)===id).max;
        if(value<0||value>max)throw Error('技能等级超出范围：'+db.skills.find(s=>String(s.id)===id).name);
        if(value)out[id]=value;else delete out[id];
      }
      if(!armor&&Object.keys(out).length>2)throw Error('护石技能超过两个');
      return out;
    }
    const normalSlots=v=>{if(!Array.isArray(v)||v.length!==3)throw Error('需要三个孔位字段');return v.map(x=>integer(x,'孔位',true)).map(n=>{if(n<0||n>4)throw Error('孔位超出 0～4');return n}).sort((a,b)=>b-a).filter(Boolean)};
    function fromRow(raw){
      let x=raw;
      if(!json){
        const c=raw.replace(/，/g,',').split(',').map(s=>s.trim());
        if(kind==='armor'){
          if(c.length<10)throw Error('防具记录缺少防御、耐性或孔位字段');
          let pairs=[];
          for(let i=10;i<c.length;i+=2)pairs.push({name_zh:c[i],level:c[i+1]??''});
          x={base:c[0],qurious:{def:c[1],elem_def:Object.fromEntries(['fire','water','thunder','ice','dragon'].map((k,i)=>[k,c[i+2]])),slot_change:c.slice(7,10),skill_change:pairs}};
        }else{
          if(c.length<7||c.slice(7).some(Boolean))throw Error('护石应有七个字段');
          x={skills:[{name_zh:c[0],level:c[1]},{name_zh:c[2],level:c[3]}],slots:c.slice(4,7)};
        }
      }
      if(!x||typeof x!=='object')throw Error('记录格式无效');
      if(kind==='armor'){
        let b=baseFor(x.base),q=x.qurious;
        if(!q||typeof q!=='object'||!q.elem_def)throw Error('缺少炼化属性');
        let defense=b.defense+integer(q.def,'防御变化',true);
        if(defense<0||defense>999)throw Error('防御超出范围');
        let res=['fire','water','thunder','ice','dragon'].map((k,i)=>b.res[i]+integer(q.elem_def[k],'耐性变化',true));
        if(res.some(v=>Math.abs(v)>99))throw Error('耐性超出范围');
        let delta=q.slot_change??[0,0,0];if(!Array.isArray(delta)||delta.length!==3)throw Error('孔位变化格式无效');
        let slots=normalSlots([0,1,2].map(i=>(b.slots[i]||0)+integer(delta[i],'孔位变化',true)));
        let skills=changes(q.skill_change??[],b.skills,true);
        return {name:b.name+' · 游猫炼化',baseId:b.id,part:b.part,gender:b.gender,defense,res,slots,skills};
      }
      let skills=changes(x.skills,{},false),slots=normalSlots(x.slots);
      let name=Object.entries(skills).map(([id,n])=>db.skills.find(s=>String(s.id)===id).name+n).join(' ')||'无技能护石';
      return {name:name+' · '+(slots.join('-')||'无孔'),baseId:'',part:'',gender:'Both',defense:0,res:[0,0,0,0,0],slots,skills};
    }
    let seen=new Set(existing.map(a=>signature(a,kind))),records=[],errors=[],duplicates=0;
    for(const {x,i} of rows){
      try{let a=fromRow(x),key=signature(a,kind);if(seen.has(key)){duplicates++;continue}seen.add(key);records.push(a)}
      catch(e){errors.push({line:i,message:e.message})}
    }
    return {records,errors,duplicates,total:rows.length};
  }
  const api={parse,signature};if(typeof module!=='undefined'&&module.exports)module.exports=api;else root.GameCatImport=api;
})(typeof globalThis!=='undefined'?globalThis:this);
