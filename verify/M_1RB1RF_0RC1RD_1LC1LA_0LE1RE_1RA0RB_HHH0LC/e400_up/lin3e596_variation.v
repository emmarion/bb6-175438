From L3 Require lin3e20_zone lin3e223_place lin3e237_amount lin3e238_formula lin3e238_poly lin3e238_range lin3e27_geo lin3e35_kap lin3e38_k2 lin3e39_inst lin3e493_match lin3e511_price lin3e511_rem lin3e511_scale lin3e514_deficit lin3e516_origin lin3e516_value lin3e522_origin lin3e522_turn lin3e555_age lin3e555_pair lin3e596_base lin3e93_sweep lin3e9_inv.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e27_geo lin3e35_kap lin3e38_k2 lin3e39_inst lin3e223_place lin3e237_amount lin3e238_poly lin3e238_formula lin3e238_range lin3e511_scale lin3e511_rem lin3e516_origin lin3e555_age lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque kap2K lam3 kap3K lin3e504_age.aged lin3e504_hist.due budget3.
From L3 Require Import lin3e9_inv lin3e596_base lin3e20_zone lin3e493_match lin3e511_price lin3e514_deficit lin3e516_value lin3e522_origin lin3e522_turn lin3e555_pair lin3e93_sweep.
Local Open Scope Z_scope.
Lemma budget_variation ka d h : (6<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 exists z, 15*(skew ka-budget3 ka (anchor ka d))=floorPart ka+variation ka d+z*mZ h.
Proof.
 intros K W. unfold skew. rewrite (triple_shift ka _ ltac:(lia)),cost_const by lia.
 set (P:=upperP ka). set (u:=anchor ka d). set (a:=4^Z.of_nat P).
 destruct (paid_low ka d (d-1) (S h) ltac:(lia) W) as [b B].
 destruct (fee_mod ka (S h) ltac:(lia) W) as [c C]. fold u in B.
 unfold comp in B. pose proof (adjust u (kap2K ka) (lift3 0) (fixedFee ka) (Z.of_nat P) (p4 ka) (weight d (d-1)) (p4 (S h)) b c B C eq_refl (upper_level ka ltac:(lia))) as E.
 fold P in E. fold boost in E. fold (bump d) in E. fold (smallPart d) (highPart d) in E.
 destruct (lift_zero a) as [z Z0].
 assert (T:(S h<=P)%nat) by (unfold P,upperP,Pnx,PK;lia).
 destruct (pow4_div _ _ T) as [q Q]. fold a in Q. fold (mZ h) in Q.
 rewrite (p4_eq (S h)) in E.
 change (Z.of_nat (upstairs ka)) with (Z.of_nat (4*P+8)).
 replace (Z.of_nat (4*P+8)) with (4*Z.of_nat P+8) by lia.
 rewrite Z0. exists (-(10*b+lift3 0*((lam2-1)*b+c))+15*q*(64-z*vL lam2 (kap2K ka) u)).
 rewrite Q. fold (mZ h) in E.
 unfold smallPart,highPart in E. unfold floorPart,variation.
 ring_simplify. ring_simplify in E. lia.
Qed.
Lemma budget_velocity ka d h : (6<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 exists z, 15*vL lam3 (kap3K ka) (budget3 ka (anchor ka d))=
  -(lam3-1)*variation ka d+z*mZ h.
Proof.
 intros K W. rewrite triple_factor by lia.
 set (a:=4^Z.of_nat (upperP ka)). set (u:=anchor ka d).
 destruct (paid_low ka d (d-1) (S h) ltac:(lia) W) as [b B].
 destruct (fee_mod ka (S h) ltac:(lia) W) as [c C]. fold u in B.
 fold (anchor ka d) in B. fold u in B. rewrite (p4_eq (S h)) in B,C. fold (mZ h) in B,C.
 assert (T:(S h<=upperP ka)%nat) by (unfold upperP,Pnx,PK;lia).
 destruct (pow4_div _ _ T) as [q Q]. fold a in Q. fold (mZ h) in Q.
 destruct (lift_zero a) as [z Z0].
 assert (R:15*vL lam2 (kap2K ka) u=
   -(lam2-1)*comp ka d (d-1)+mZ h*((lam2-1)*b+c)).
 { unfold vL. replace (15*((lam2-1)*u+kap2K ka)) with
     ((lam2-1)*(15*u)+15*kap2K ka) by ring. rewrite B,C. ring. }
 replace (lam3-1) with (weight3*(lam2-1)) by reflexivity.
 exists (weight3*(boost*((lam2-1)*b+c)+15*(lam2-1)*q*z*vL lam2 (kap2K ka) u)).
 rewrite Z0,Q. fold boost.
 replace (variation ka d) with (boost*comp ka d (d-1)) by (unfold variation,bump,comp;ring).
 unfold boost. generalize R. generalize (vL lam2 (kap2K ka) u). generalize (comp ka d (d-1)),(mZ h),(lift3 0),lam2,weight3.
 intros X M L l w V E.
 replace (15*(w*(10+(l-1)*(L+q*M*z))*V)) with
   (w*(10+(l-1)*L)*(15*V)+15*w*(l-1)*q*M*z*V) by ring.
 rewrite E. ring.
Qed.
Lemma initial_pair ka t h :
 (6<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 let a:=variation ka (2+2*t) in
 exists u v, 15*(skew ka-ageBase ka t)=floorPart ka+a+u*mZ h /\
 15*vL lam3 (kap3K ka) (ageBase ka t)= -(lam3-1)*a+v*mZ h.
Proof.
 intros K W. induction t as [|t IH].
 - destruct (budget_variation ka 2 h K W) as [u E].
   destruct (budget_velocity ka 2 h K W) as [v V].
   exists u,v. cbv zeta. unfold ageBase. rewrite exact_initial by exact K. exact (conj E V).
 - destruct IH as (u & v & E & V). exists (u-v),(lam3*v).
   cbv zeta. rewrite variation_shift. exact (tick_algebra _ _ _ _ _ _ _ _ _ E V).
Qed.
Lemma regular_pair ka t j h :
 (6<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 let a:=muL lam3^Z.of_nat j*variation ka (2+2*t) in
 exists u v, 15*(skew ka-ageValue ka t j)=floorPart ka+a+u*mZ h /\
 15*vL lam3 (kap3K ka) (ageValue ka t j)= -(lam3-1)*a+v*mZ h.
Proof.
 intros K W. induction j as [|j IH].
 - cbv zeta. change (muL lam3^Z.of_nat 0) with 1. rewrite Z.mul_1_l.
   exact (initial_pair ka t h K W).
 - destruct IH as (u & v & E & V).
   exists (u-4*v),(muL lam3*v). cbv zeta.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. rewrite <-Z.mul_assoc.
   exact (age_algebra _ _ _ _ _ _ _ _ _ E V).
Qed.
Theorem regular_residue_at ka t j h x :
 (6<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 15*Z.of_N x=ageSmall (2+2*t) j+p4 ka*ageHigh (2+2*t) j ->
 ageValue ka t j mod mZ h = (-3*Z.of_nat (upstairs ka)-9-Z.of_N x) mod mZ h.
Proof.
 intros K W X. destruct (regular_pair ka t j h K W) as (u & v & E & _).
 apply (cancel15 _ _ _ u). fold (skew ka).
 replace (15*(skew ka-Z.of_N x-ageValue ka t j)) with
    (15*(skew ka-ageValue ka t j)-15*Z.of_N x) by ring.
 rewrite E,X. unfold ageSmall,ageHigh,stretched,floorPart,variation. ring.
Qed.
