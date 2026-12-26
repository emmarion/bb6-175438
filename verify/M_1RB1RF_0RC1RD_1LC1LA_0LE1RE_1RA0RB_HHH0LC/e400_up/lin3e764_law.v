From L3 Require lin3e221_loop lin3e653_site lin3e655_edge lin3e682_law lin3e764_clock lin3e764_init lin3e764_keep lin3e764_map lin3e764_roll.
From Coq Require Import Arith Lia NArith ZArith List String.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e653_site lin3e655_edge lin3e682_law lin3e764_clock lin3e764_keep lin3e764_map lin3e764_init lin3e764_roll.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque atCutoff pinnedZ lin3e763_chain.windowRows ordinary.
Theorem arithmetic_site k z : z+7<=k ->
 cutoffZ k z=readingZ z (selectZ k z).
Proof.
 intro L. rewrite cutoff_frontZ by lia. unfold selectZ.
 replace (k-7) with (z+(k-7-z)) at 1 by lia.
 rewrite choose_regular by lia. destruct (ordinary k z) as [m s].
 apply choose_shift. lia.
Qed.
Local Transparent pinnedZ atCutoff.
Lemma exact_shift n z R dst :
 let k:=level n in z+7<=k -> lastTail k (k-7) R -> pinnedZ z n (selectZ k z) R dst ->
 atCutoff n (cutoffZ k z) dst.
Proof.
 intros k L T (P & M & _ & F & _ & J & G & a & b & t & E).
 rewrite arithmetic_site by exact L. unfold readingZ,atCutoff.
 exists (row (selectZ k z)),(initial (selectZ k z)),R. exists G,a,b,t.
 exact (conj P (conj M (conj F (conj J (conj T E))))).
Qed.
