From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e116_abs lin3e38_lvk lin3e213_contact lin3e213_train lin3e214_end lin3e216_room lin3e371_end lin3e628_lane lin3e628_space lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 trv.
Definition driveBand e J := (p4 e<=3*J /\ 2*J+32<=7*p4 e)%Z.
Lemma drive_band q p d f :
 let e:=endHeight q p in let V:=endValue q p d in
 10<=p -> p+5<=q<=2*p -> (p4 q<=2*d)%Z ->
 (p4 e<=V)%Z -> (Z.of_nat f<=p4 (e-1))%Z -> driveBand e (V-Z.of_nat f).
Proof.
 intros e V P Q L U G.
 pose proof (lin3e38_lvk.p4_lin q ltac:(lia)) as B. rewrite <-p4_eq in B.
 assert (X:(p4 q<=3*value q d)%Z) by (pose proof (base_range q);unfold value;lia).
 pose proof (proj2 (wide_train_lower q p (value q d) ltac:(unfold wide_scales4;lia) X)) as Y.
 change (p4 (p+q)<=4*trainOut q p d)%Z in Y.
 unfold driveBand. split.
 - assert (A:p4 e=(4*p4 (e-1))%Z).
   { unfold e,endHeight. replace (S (p+q)-1) with (p+q) by lia. apply fourS. }
   lia.
 - unfold V,endValue,dvValue,e,endHeight. rewrite fourS. lia.
Qed.
Lemma train_credit e u J :
 let y:=u+e in let t:=trv u J in
 wide_scales4 e u -> driveBand e J ->
 bres t=2 /\ (4*p4 u<=t /\ 2*t+8*p4 u<=7*p4 y)%Z.
Proof.
 intros y t H [L U].
 destruct (wide_train_lower e u J H L) as [D B]. split;[exact D|].
 destruct H as [P Q]. unfold y,t.
 split.
 - pose proof (compare_p4 2 e ltac:(lia)) as A. change (16<=p4 e)%Z in A.
   rewrite p4plus in B. pose proof (four_pos u). nia.
 - pose proof (trv_formula u J). rewrite p4plus. pose proof (four_pos u).
   pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 u) ltac:(lia) U). nia.
Qed.
