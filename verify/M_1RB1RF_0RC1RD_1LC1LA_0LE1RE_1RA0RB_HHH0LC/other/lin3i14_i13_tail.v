From L3 Require lin3e628_ratio lin3i14_f29_edge lin3i14_f29_tail.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e584_plan lin3e584_row lin3e626_kind lin3i14_e626_kind lin3b2_rle.
Import ListNotations.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma tail_pinned (t:bool) u r k z R :
 k=z+7 -> lin3i14_f29_tail.stableTail t u r k z R ->
 let q:=S (Pnx (dP (lin3e584_row.profile k (S z)))) in
 let s:=lin3i14_e626_kind.nextKind (lin3e626_kind.Swept t) r in
 let p:=lin3i14_e626_kind.nextSize (lin3e626_kind.Swept t) u (lin3e584_plan.altitude k (S z)) r in
 exists rho,rho<4 /\ lin3e628_ratio.stableSize s p q /\
  lin3i14_e626_kind.suffix (lin3i14_e626_kind.nextKind s rho) (lin3i14_e626_kind.nextSize s p q rho)=den R 0inf.
Proof.
 intros E (s & p & rho & Lo & (St & Fs) & Sf). cbv zeta in St,Sf.
 replace (k-7-z) with 0 in St,Fs,Sf by lia. replace (S z+0) with (S z) in St,Sf by lia.
 cbn [lin3i14_f29_edge.fromStart] in Fs. destruct Fs as [-> ->].
 exists rho. exact (conj Lo (conj St Sf)).
Qed.
