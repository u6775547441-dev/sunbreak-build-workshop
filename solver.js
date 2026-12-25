/* Search pipeline: candidate-profile compression, admissible upper bounds,
   failed-state memoization, failure-dominance pruning, layered equipment DFS,
   and deterministic decoration assignment. Distinct real equipment members
   are retained inside compressed profiles; only proven failures are dominated. */
const PARTS=['head','chest','arms','waist','legs'],MAX_RESULTS=50;
const weights=[0,1,32,1024,32768],slotValue=s=>s.reduce((a,n)=>a+weights[n],0);
const zero=n=>Array(n).fill(0);
const sortedSlots=s=>(s||[]).filter(x=>x>=1&&x<=4).slice().sort((a,b)=>a-b);
const skillEntries=s=>Object.entries(s||{}).filter(([,n])=>n>0).sort(([a],[b])=>a.localeCompare(b));
function equipmentKey(p){return JSON.stringify([p.part||'talisman',p.part&&p.part!=='talisman'?(p.baseId||p.id):p.id==='none'?'none':'talisman',sortedSlots(p.slots),skillEntries(p.skills),p.defense||0,p.res||[]])}
function counts(slots){let a=[0,0,0,0];for(const s of slots)for(let i=0;i<s;i++)a[i]++;return a}
function solve(db,input,progress=()=>{}){
 const start=Date.now(),limit=input.limitMs||0;
 const req=input.required.filter(x=>x.level>0),m=req.length,cap=req.map(g=>g.level),id=req.map(g=>String(g.id));
 const vect=p=>id.map((i,k)=>Math.min(cap[k],p.skills[i]||0)),add=(a,b)=>a.map((v,i)=>Math.min(cap[i],v+b[i]));
 const complete=v=>v.every((x,i)=>x>=cap[i]);
 const jewels=db.decos.map(d=>({...d,v:vect(d)})).filter(d=>d.v.some(x=>x>0));
 // Smaller or equally sized stronger jewels suffice for a first feasibility
 // witness. Alternative effective skill combinations use the original list.
 const jlist=jewels.filter((a,i)=>!jewels.some((b,j)=>j!==i&&b.slot<=a.slot&&b.v.every((v,k)=>v>=a.v[k])&&(b.slot<a.slot||b.v.some((v,k)=>v>a.v[k])||j<i)));
 const minJ=id.map((_,i)=>Math.min(5,...jlist.filter(j=>j.v[i]>0).map(j=>j.slot)));
 const rarity=minJ.map(s=>[0,1,2,4,7,16][s]);
 const rank=(p,v)=>p.v.reduce((s,x,i)=>s+Math.min(x,cap[i]-(v?.[i]||0))*rarity[i],0)+slotValue(p.slots)/32768;
 const allow=a=>!a.gender||a.gender==='Both'||!input.gender||a.gender===input.gender;
  // Armor source is restricted to the user's saved anomaly-crafting records.
 let armor=PARTS.map(p=>input.augments.filter(a=>a.part===p&&allow(a)));
 if(input.locks)armor=armor.map((g,i)=>input.locks[PARTS[i]]?g.filter(a=>a.id===input.locks[PARTS[i]]):g);
 let charms=input.talismans.concat([{id:'none',name:'不使用护石',slots:[],skills:{},defense:0}]);
 if(input.talismanLock)charms=charms.filter(a=>a.id===input.talismanLock);
 const raw=[...armor.map(g=>g.length),charms.length];
 if(armor.some(g=>!g.length)||!charms.length)return {status:'empty',message:'至少一个部位没有可选装备，请检查搜索范围、角色性别或锁定条件。',nodes:0,results:[]};
 function bucket(g){
  let map=new Map(),seen=new Set();
  for(const raw of g){let a={...raw,slots:sortedSlots(raw.slots),defense:raw.defense||0},eq=equipmentKey(a);if(seen.has(eq))continue;seen.add(eq);
   let v=vect(a),k=v.join(',')+'|'+a.slots.join('');
   if(!map.has(k))map.set(k,{v,slots:a.slots,c:counts(a.slots),members:[]});
   map.get(k).members.push(a);
  }
  return [...map.values()].map(b=>({...b,members:b.members.sort((a,b)=>b.defense-a.defense)}));
 }
 let groups=armor.map(bucket);charms=bucket(charms);
 // Candidate-profile compression: each bucket is one unique target-skill /
 // socket-capacity profile, while members retain every distinct real item.
 // Search the most selective armor layer first, then build all suffix bounds
 // from this exact order (bounds must match DFS layer order).
 groups.sort((a,b)=>a.length-b.length);
 const kept=[...groups.map(g=>g.reduce((n,b)=>n+b.members.length,0)),charms.reduce((n,b)=>n+b.members.length,0)];
 const profileCount=groups.reduce((n,g)=>n+g.length,0)+charms.length;
 const n=groups.length,remain=Array(n+1),remSlots=Array(n+1);
 remain[n]=zero(m);remSlots[n]=zero(4);
 for(let k=n-1;k>=0;k--){
  remain[k]=remain[k+1].map((v,i)=>v+Math.max(...groups[k].map(p=>p.v[i])));
  remSlots[k]=remSlots[k+1].map((v,i)=>v+Math.max(...groups[k].map(p=>p.c[i])));
 }
 const maxJ=Array.from({length:5},(_,s)=>id.map((_,i)=>Math.max(0,...jlist.filter(d=>d.slot<=s).map(d=>d.v[i]))));
 // Joint admissible bounds: scarce skills and total target levels compete for
 // the same equipment and sockets. Each bound is an overestimate, never an
 // assumed optimal skill-equivalence score.
 const masks=[id.map(()=>1),rarity,...[2,3,4,5].map(s=>minJ.map(x=>x>=s?1:0))].filter(x=>x.some(Boolean));
 const bounds=masks.map(w=>{
  const dot=v=>v.reduce((sum,x,i)=>sum+x*w[i],0);
  const rest=Array(n+1).fill(0);
  for(let k=n-1;k>=0;k--)rest[k]=rest[k+1]+Math.max(...groups[k].map(p=>dot(p.v)));
  const j=Array.from({length:5},(_,s)=>Math.max(0,...jlist.filter(d=>d.slot<=s).map(d=>dot(d.v))));
  return {w,rest,j};
 });
 function feasibleBound(v,c,k){
  for(let i=0;i<m;i++){let total=v[i]+remain[k][i];for(let s=0;s<4;s++)total+=(c[s]+remSlots[k][s])*(maxJ[s+1][i]-maxJ[s][i]);if(total<cap[i])return false}
  for(const {w,rest,j} of bounds){let deficit=0;for(let i=0;i<m;i++)deficit+=(cap[i]-v[i])*w[i];let supply=rest[k];for(let s=0;s<4;s++)supply+=(c[s]+remSlots[k][s])*(j[s+1]-j[s]);if(supply<deficit)return false}
  return true;
 }
 let nodes=0,leaves=0,pruned=0,work=0,started=0,finished=0,stopped=false;
 let failCacheHits=0,dominancePruned=0,boundPruned=0,decoMemoHits=0;
 const results=[],seenResults=new Set(),equipmentWitnesses=[],fail=Array.from({length:n},()=>new Set()),failFrontier=Array.from({length:n},()=>[]),decoMemo=new Map();
 // Pareto frontier of proven-infeasible states per armor layer. If a state
 // with at least as many requested skills AND at least as much socket capacity
 // is already impossible, this weaker state is impossible too.
 const DOMINANCE_FRONTIER_LIMIT=384;
 function rememberFailure(k,v,c,key){
  if(k>=n)return;
  const table=fail[k];if(table.size>180000)table.clear();table.add(key);
  const frontier=failFrontier[k];
  if(frontier.some(x=>x.v.every((z,i)=>z>=v[i])&&x.c.every((z,i)=>z>=c[i])))return;
  for(let i=frontier.length-1;i>=0;i--)if(v.every((z,j)=>z>=frontier[i].v[j])&&c.every((z,j)=>z>=frontier[i].c[j]))frontier.splice(i,1);
  frontier.push({v:v.slice(),c:c.slice()});
  if(frontier.length>DOMINANCE_FRONTIER_LIMIT)frontier.splice(0,frontier.length-DOMINANCE_FRONTIER_LIMIT);
 }
 const full=()=>results.length>=MAX_RESULTS;
 const stats=()=>({results:results.slice(),best:results[0]||null,nodes,leaves,pruned,failCacheHits,dominancePruned,boundPruned,decoMemoHits,elapsed:Date.now()-start,raw,kept,profilesKept:profileCount,talismanCandidates:charms.length,talismanStarted:started,talismanFinished:finished});
 function checkpoint(){if(limit&&Date.now()-start>=limit)stopped=true;if((work&2047)===0)progress(stats())}
 const maxSkill=new Map((db.skills||[]).map(x=>[String(x.id),x.max])),jewelMap=new Map(db.decos.map(j=>[j.id,j]));
 function totalSkills(pieces,placements){let s={};for(const p of [...pieces,...placements.filter(x=>x.jewel!=null).map(x=>jewelMap.get(x.jewel))])for(const [k,v] of Object.entries(p.skills))s[k]=(s[k]||0)+v;return Object.fromEntries(skillEntries(s).map(([k,v])=>[k,Math.min(v,maxSkill.get(k)??v)]))}
 function record(pieces,placements){
  const skills=totalSkills(pieces,placements);if(!req.every(g=>(skills[g.id]||0)>=g.level))throw Error('搜索结果校验失败');
  const gear=pieces.map(equipmentKey).sort().join('|');
  // Only identical socket assignments are duplicates. Swapping jewels between
  // differently-sized sockets remains a distinct build.
  // Socket swaps are not distinct builds: identify a decoration layout by
  // the multiset of jewel IDs, independent of which compatible socket receives
  // each jewel. Keep one deterministic valid placement for display.
  const canonicalPlacements=placements.slice().sort((a,b)=>
   a.size-b.size || String(a.jewel??'').localeCompare(String(b.jewel??''))
  );
  const jewelMultiset=canonicalPlacements.filter(x=>x.jewel!=null).map(x=>x.jewel).sort((a,b)=>String(a).localeCompare(String(b)));
  const key=JSON.stringify([gear,jewelMultiset]);
  if(seenResults.has(key))return;seenResults.add(key);
  const resistance=pieces.reduce((sum,p)=>sum+(p.res||[]).reduce((a,v)=>a+(Number(v)||0),0),0);
  const score=[0,slotValue(placements.filter(x=>x.jewel==null).map(x=>x.size)),pieces.reduce((s,p)=>s+p.defense,0)];
  results.push({score,resistance,pieces:pieces.map(p=>({id:p.id,name:p.name,part:p.part||'talisman',skills:p.skills,slots:p.slots,defense:p.defense,res:p.res||[]})),placements:canonicalPlacements,skills});
  results.sort((a,b)=>b.resistance-a.resistance);
  progress(stats());
 }
 // Produce a single feasible witness quickly; memoized witnesses can safely
 // be reused for other equipment with the same requested-skill/socket state.
 function* decorate(v,s){
  if(stopped||full())return null;
  if((++work&511)===0){checkpoint();yield;if(stopped||full())return null}
  if(complete(v))return s.map(size=>({size,jewel:null}));
  if(!s.length)return null;
  const key=v.join(',')+'|'+s.join('');if(decoMemo.has(key)){decoMemoHits++;return decoMemo.get(key)}
  if(!feasibleBound(v,counts(s),n)){decoMemo.set(key,null);return null}
  const [size,...rest]=s;
  const choices=jlist.filter(j=>j.slot<=size&&j.v.some((x,i)=>x>0&&v[i]<cap[i])).map(j=>({j,s:rank({...j,slots:[]},v)})).sort((a,b)=>b.s-a.s||Number(b.j.slot===size)-Number(a.j.slot===size)||b.j.slot-a.j.slot);
  for(const {j} of choices){let p=yield* decorate(add(v,j.v),rest);if(stopped||full())return null;if(p){let ans=[{size,jewel:j.id},...p];decoMemo.set(key,ans);return ans}}
  let p=yield* decorate(v,rest);if(stopped||full())return null;
  let ans=p?[{size,jewel:null},...p]:null;if(decoMemo.size>160000)decoMemo.clear();decoMemo.set(key,ans);return ans;
 }
 // Once a bucket combination succeeds, expand all its distinct equipment
 // identities (same target vector does not mean same armor or talisman).
 function* expand(buckets,i,pieces,placements){
  if(stopped||full())return;
  if((++work&511)===0){checkpoint();yield;if(stopped||full())return}
  if(i===buckets.length){record(pieces,placements);if(!full())equipmentWitnesses.push(pieces.slice());yield;return}
  for(const p of buckets[i].members){yield* expand(buckets,i+1,pieces.concat(p),placements);if(stopped||full())return}
 }
 function* dfs(k,v,slots,c,chosen,order){
  if(stopped||full())return false;nodes++;
  if((++work&511)===0){checkpoint();yield;if(stopped||full())return false}
  // Check proven-failure memo entries before the comparatively expensive
  // admissible-bound calculation. A bound-pruned state is also a proven
  // failure and can be memoized for later talisman/equipment branches.
  let key=null,table=null;
  if(k<n){
   key=v.join(',')+'|'+slots.join('');table=fail[k];
   if(table.has(key)){pruned++;failCacheHits++;return false}
   // Dominance pruning consults only proven failures, never successful
   // equipment profiles, so it cannot erase a valid distinct build.
   if(failFrontier[k].some(x=>x.v.every((z,i)=>z>=v[i])&&x.c.every((z,i)=>z>=c[i]))){pruned++;dominancePruned++;return false}
  }
  if(!feasibleBound(v,c,k)){
   pruned++;boundPruned++;
   if(table)rememberFailure(k,v,c,key);
   return false;
  }
  if(k===n){leaves++;let d=yield* decorate(v,slots);if(d&&!stopped&&!full()){yield* expand(chosen,0,[],d);return true}return false}
  let found=false;
  for(const p of order[k]){const ns=slots.concat(p.slots).sort((a,b)=>a-b);if(yield* dfs(k+1,add(v,p.v),ns,c.map((x,i)=>x+p.c[i]),chosen.concat(p),order))found=true;if(stopped||full())return found}
  if(!found)rememberFailure(k,v,c,key);return found;
 }
 const ws=sortedSlots(input.weaponSlots),wc=counts(ws);
 function* branch(t){const order=groups.map(g=>g.slice());
  yield* dfs(0,t.v,ws.concat(t.slots).sort((a,b)=>a-b),wc.map((x,i)=>x+t.c[i]),[t],order);
 }
 let pending=[];
 for(const t of charms){if(limit&&Date.now()-start>=limit){stopped=true;break}started++;let g=branch(t),step=g.next();if(step.done)finished++;else pending.push(g);if(stopped||full())break}
 while(pending.length&&!stopped&&!full()){let next=[];for(const g of pending){if(limit&&Date.now()-start>=limit){stopped=true;break}let step=g.next();if(step.done)finished++;else next.push(g);if(stopped||full())break}pending=next}
 // When equipment variants are exhausted, enumerate target-relevant
 // jewel multisets (not assignments). In any matching of jewels to sockets,
 // assigning the next jewel to the smallest fitting socket is safe by
 // exchanging its original socket with the one it displaced.
 const altJewels=jewels.slice().sort((a,b)=>rank({...b,slots:[]})-rank({...a,slots:[]})||b.slot-a.slot);
 function* recordAssignments(pieces,sockets,jewelIds){
  // A jewel multiset is one build. Assign jewels deterministically to the
  // smallest compatible sockets instead of enumerating socket permutations.
  const ordered=jewelIds.map(id=>jewelMap.get(id)).filter(Boolean)
   .sort((a,b)=>a.slot-b.slot||String(a.id).localeCompare(String(b.id)));
  const available=sockets.slice().sort((a,b)=>a-b).map((size,index)=>({size,index,used:false}));
  const placements=[];
  for(const jewel of ordered){
   const socket=available.find(x=>!x.used&&x.size>=jewel.slot);
   if(!socket)return;
   socket.used=true;
   placements.push({size:socket.size,jewel:jewel.id});
  }
  for(const socket of available)if(!socket.used)placements.push({size:socket.size,jewel:null});
  placements.sort((a,b)=>a.size-b.size||String(a.jewel??'').localeCompare(String(b.jewel??'')));
  record(pieces,placements);
  yield;
 }
 function* alternatives(pieces,v,s,placements,actual,seen,minIndex=0,allSockets=s){
  if(stopped||full())return;
  if((++work&511)===0){checkpoint();yield;if(stopped||full())return}
  if(complete(v)){yield* recordAssignments(pieces,allSockets,placements.map(x=>x.jewel));return}
  if(!s.length||!feasibleBound(v,counts(s),n))return;
  const key=JSON.stringify([minIndex,s,v,skillEntries(actual),placements.map(x=>x.jewel)]);
  if(seen.has(key))return; if(seen.size>120000)seen.clear();seen.add(key);
  for(let i=minIndex;i<altJewels.length;i++){
   const j=altJewels[i],slotIndex=s.findIndex(size=>size>=j.slot);if(slotIndex<0)continue;
   const nv=add(v,j.v);if(nv.every((x,k)=>x===v[k]))continue;
   const rest=s.slice(),size=rest.splice(slotIndex,1)[0],next={...actual};
   for(const [k,x] of Object.entries(j.skills))next[k]=Math.min((next[k]||0)+x,maxSkill.get(k)??Infinity);
   yield* alternatives(pieces,nv,rest,placements.concat({size,jewel:j.id}),next,seen,i,allSockets);if(stopped||full())return;
  }
 }
 if(!stopped&&!full()){
  let pending=equipmentWitnesses.map(p=>{const sockets=ws.concat(...p.map(a=>a.slots)).sort((a,b)=>a-b);return alternatives(p,p.reduce((v,a)=>add(v,vect(a)),zero(m)),sockets,[],totalSkills(p,[]),new Set(),0,sockets)});
  while(pending.length&&!stopped&&!full()){let next=[];for(const g of pending){if(limit&&Date.now()-start>=limit){stopped=true;break}if(!g.next().done)next.push(g);if(stopped||full())break}pending=next}
 }
 return {status:full()?'capped':stopped?'limited':results.length?'complete':'impossible',...stats()};
}
if(typeof module!=='undefined')module.exports={solve,slotValue,equipmentKey};
else self.onmessage=e=>{try{let last=0,count=0;const result=solve(e.data.db,e.data.input,p=>{const fresh=p.results.length>count;if(fresh||Date.now()-last>250){count=p.results.length;last=Date.now();self.postMessage({type:'progress',...p})}});self.postMessage({type:'done',...result})}catch(e){self.postMessage({type:'error',message:e.message})}};
