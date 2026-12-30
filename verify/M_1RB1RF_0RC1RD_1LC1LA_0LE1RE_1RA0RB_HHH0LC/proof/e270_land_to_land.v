(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c7_to_e531_head d0_to_e18_cycle e15_to_e17_bval e28_to_e28_merge e35_to_e702_origin e482_to_e575_prices
 e38_to_e239_charge e38_to_e38_fin e39_to_e311_floor e39_to_w48_pow e9_to_e16_pi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e270_land.
Import lin3k_phi lin3s7_blk lin3e15_ucls lin3e15_cross lin3e39_ncfz lin3e40_x lin3e267_law lin3e269_low lin3e516_checkwin.
Local Open Scope N_scope.
Notation classAt := lin3e41_tow.classAt.
Definition matches i cl := cl=classAt i.
(* In each class use the ordinary input and form the merge ending
   directly from its value and the correction for a mark. *)
Lemma endings i :
 let cl:=classAt i in let d:=landing_bias i in
 let v:=map unfz (uvi cl) in let t:=lowW (4*Tv v+20-4*d) (S (length v)) in
 ends cl d v t /\
 ((tail4096 i+Z.of_N d) mod 4^Z.of_nat (S (length v))=Z.of_N (Tv v))%Z.
Proof.
 do 10 (destruct i as [|i];[vm_compute;repeat split;repeat constructor;congruence|]).
 vm_compute;repeat split;repeat constructor;congruence.
Qed.
Lemma landing_ends ka i cl X w :
 (3<=ka)%nat -> matches i cl -> (1024|w)%Z -> Z.of_N X=(target ka i+w)%Z ->
 let d:=landing_bias i in
 exists v t, ends cl d v t /\ (X+d) mod 4^N.of_nat (S (length v))=Tv v.
Proof.
 intros K -> [b B] E d. destruct (target_tail ka i K) as [z Z0].
 destruct (endings i) as [A R]. eexists _,_. split;[exact A|].
 apply N2Z.inj. rewrite N2Z.inj_mod,N2Z.inj_add,N2Z.inj_pow,nat_N_Z.
 change (Z.of_N 4) with 4%Z.
 destruct A as (_ & _ & _ & _ & _ & _ & _ & L & _).
 set (m:=length (map unfz (uvi (classAt i)))) in *.
 fold d in R. rewrite <-R.
 assert (D:exists t,(1024=t*4^Z.of_nat (S m))%Z).
 { exists (4^Z.of_nat (4-m))%Z. rewrite <-Z.pow_add_r by lia.
   replace (Z.of_nat (4-m)+Z.of_nat (S m))%Z with 5%Z by lia. reflexivity. }
 destruct D as [t D].
 replace (Z.of_N X+Z.of_N d)%Z with
   (tail4096 i+Z.of_N d+((4*z+b)*t)*4^Z.of_nat (S m))%Z
   by (rewrite <-Z.mul_assoc,<-D;lia).
 apply Z_mod_plus_full.
Qed.
End lin3e270_land.

Module lin3e270_complete.
Import lin3s7_blk lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e35_kap lin3e38_lvl lin3e28_merge
 lin3e39_inst lin3e267_law lin3e267_class lin3e269_low lin3e269_high lin3e270_range
 lin3e270_land lin3e516_checkwin.
Local Open Scope Z_scope.
Local Opaque target PL AP.
(* The class c+w reads T, so c reads X=T+w.  Both tests use the
   quotient of 3P+9+c+X by m.  The merge uses it with modulus 4m. *)
Theorem paired_windows ka i cl h c w X :
 (3<=ka)%nat -> (2*S h<=PbK ka)%nat -> (h<=PL ka 2)%nat -> (5<=h)%nat -> matches i cl ->
 (1024|w) -> (c+w) mod mZ h=residue ka h i -> Z.of_N X=target ka i+w ->
 room (sizeAt ka i) h (Z.of_N X) ->
 (forall j, (1<=j<=h)%nat -> clearance (target ka i+Z.of_N (landing_bias i)+w) j) ->
 windows ka i cl h c.
Proof.
 intros K J U H Cl D C E Room Clear. set (P:=sizeAt ka i) in *.
 destruct (room_nat _ _ _ X Room eq_refl) as (L & B & X0 & Y).
 destruct (landing_ends ka i cl X w K Cl D E) as (v & t & A & Rem).
 set (d:=landing_bias i) in *.
 assert (W:okW (lowW (X+d) h)).
 { apply (room_ok _ 0 _ I). intros j J0. rewrite N2Z.inj_add,E. replace (target ka i+w+Z.of_N d)
     with (target ka i+Z.of_N d+w) by ring. exact (Clear j J0). }
 refine (paired_digits cl d v t P h c (X+d) (4*X+20) A (regPL ka (S (S i)) K)
   (PL_mod4 ka (S i)) ltac:(lia) ltac:(clear - B;lia) _ ltac:(clear - Y;lia) Rem W).
 destruct (target_read ka h i K J U) as [q R]. change (PL ka (S (S i))) with P in R.
 pose proof (Z.div_mod (c+w) (mZ h) ltac:(pose proof (mZ_pos h);lia)) as M. rewrite C in M.
 exists (q+(c+w)/mZ h). rewrite N2Z.inj_add,Z.mul_add_distr_r,(Z.mul_comm q).
 rewrite (Z.mul_comm ((c+w)/mZ h)). clear - R M E. lia.
Qed.
Theorem higher_windows ka i cl :
 (3<=ka)%nat -> (2*S (span ka i)<=PbK ka)%nat -> (span ka i<=PL ka 2)%nat -> matches i cl ->
 windows ka i cl (span ka i) (residue ka (span ka i) i).
Proof.
 intros K J U Cl. pose proof (in_range ka i K) as R.
 set (X:=Z.to_N (target ka i)).
 assert (E:Z.of_N X=target ka i) by (unfold X;rewrite Z2N.id;[reflexivity|unfold room in R;lia]).
 apply (paired_windows ka i cl _ _ 0 X K J U ltac:(unfold span;lia) Cl (Z.divide_0_r _)).
 - rewrite Z.add_0_r. unfold residue. apply Z.mod_mod. pose proof (mZ_pos (span ka i));lia.
 - lia.
 - rewrite E. exact R.
 - intros j H. rewrite Z.add_0_r,<- (Z.mul_1_l (target ka i)).
   apply (all_clear ka i _ _ 1 j K);[left;auto|unfold span in H;lia].
Qed.
End lin3e270_complete.
