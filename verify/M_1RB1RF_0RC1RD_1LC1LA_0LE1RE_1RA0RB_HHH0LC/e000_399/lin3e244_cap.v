From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo lin3e34_tr lin3e39_link.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e39_inst lin3e238_guard lin3e40_l3.
Import ListNotations.
From L3 Require Import lin3e243_place lin3e243_affine lin3e243_range.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma shift_add ka n m r :
 vL lam3 (kap3K ka) (shift3 ka (m+n) r)=
 lam3^Z.of_nat m*vL lam3 (kap3K ka) (shift3 ka n r).
Proof.
 induction m as [|m IH].
 - rewrite Z.pow_0_r,Z.mul_1_l. reflexivity.
 - change (vL lam3 (kap3K ka) (scG lam3 (kap3K ka) (shift3 ka (m+n) r)) =
     lam3^Z.of_nat (S m)*vL lam3 (kap3K ka) (shift3 ka n r)).
   rewrite vL_scG,IH,Nat2Z.inj_succ,Z.pow_succ_r by lia.
   rewrite Z.mul_assoc. reflexivity.
Qed.
Lemma series_cap ka r h n rs :
 series3 ka r h -> (length rs+n<=h)%nat ->
 capS lam3 (kap3K ka) (M3K ka) (shift3 ka n r) rs.
Proof.
 intros S0a L. set (m:=length rs) in *.
 pose proof (proj2 (S0a _ L)) as C.
 pose proof (proj2 (proj2 (proj1 (S0a n ltac:(lia))))) as A.
 unfold capS in C |- *. cbn [length] in C. rewrite !Z.pow_0_r,!Z.mul_1_l in C.
 rewrite shift_add in C.
 fold m. eapply Z.le_trans;[|apply Z.mul_le_mono_nonneg_l;
   [apply Z.pow_nonneg;pose proof lam3_ge;lia|exact C]].
 rewrite Z.mul_assoc,<-Z.pow_mul_l by lia. apply Z.mul_le_mono_nonneg_r;[exact A|].
 apply Z.pow_le_mono_l. split;vm_compute;discriminate.
Qed.
Definition aligned3 ka d st :=
 pre3 ka st /\ First (ka+7) (c3h ka) lam3 (kap3K ka) (lo3K ka) d (rsOf st).
Lemma align3 ka d st :
 allows3 ka (scG lam3 (kap3K ka) d) ->
 pre3 ka st -> (match rsOf st with []=>True | x::_=>x=d end) ->
 aligned3 ka (scG lam3 (kap3K ka) d) st.
Proof.
 intros ((M & B & V) & _) P H. split;[exact P|].
 split;[exact M|]. split;[exact B|].
 destruct (rsOf st) as [|x tl];[exact V|]. rewrite H. reflexivity.
Qed.
