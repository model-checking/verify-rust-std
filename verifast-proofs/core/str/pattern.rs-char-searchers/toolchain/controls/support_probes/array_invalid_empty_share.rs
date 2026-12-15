/*@
lem invent(k:lifetime_t,t:thread_id_t,p:*[u8;0])
  req true;
  ens [_]Array_share::<u8,0>()(k,t,p);
{ close Array_share::<u8,0>()(k,t,p); leak Array_share::<u8,0>()(k,t,p); }
@*/
fn main() {}
