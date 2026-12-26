From Coq Require Import Arith Lia NArith ZArith List String.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e476_step lin3e653_site lin3e655_edge lin3e682_law lin3e686_select lin3e687_row lin3e764_map lin3e784_clock lin3e784_keep lin3e784_model lin3e784_site.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque cutoffZ cutoffE dbAt startDepth selectE.
Lemma read_early n z R dst :
 let k:=level n in z+7<=k -> lastTail k (k-7) R -> pinnedE z n (selectE k z) R dst ->
 atCutoff n (cutoffE k z) dst.
Proof.
 intros k L T (P & M & _ & F & _ & J & G & a & b & t & E).
 rewrite early_site by exact L. unfold readE,atCutoff.
 exists (row (selectE k z)),(initial (selectE k z)),R. exists G,a,b,t.
 exact (conj P (conj M (conj F (conj J (conj T E))))).
Qed.
Definition entryCutoff k t u :=
 let z:=startDepth k (reserve_at t u) in
 if k =? z+6 then cutoffZ k (z-1)
 else if u+3 <=? dbAt k z then cutoffE k z
 else cutoffZ k z.
