(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Helper.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure d40_to_r20_jumpc e106_to_e194_cut e115_to_e362_gate e126_to_e402_gate e17_to_f74_low
 e197_to_e213_contact e213_to_e220_choice e213_to_e221_partial e30_to_e40_chk e33_to_e115_p10 e83_to_e89_tokj e84_to_zq_form e89_to_e701_range
 e92_to_e509_factor.
From L3 Require lin3e221_loop.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e225_return.
Import lin3t_round lin3b1_jump lin3c3_marker lin3r20_round lin3e190_merge lin3e38_lvk lin3e213_train lin3e203_ret lin3e214_end lin3e214_five
 lin3e215_cut lin3e216_gap lin3e203_parent lin3e201_apply lin3e216_five lin3e217_train lin3e218_limit lin3e216_room lin3e218_pair lin3e218_zero
 lin3e218_return lin3e221_partial lin3e221_loop lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma output_pos n nn a v g h :
 ready_pair n nn a v g h -> 0<=outputV n a v g.
Proof.
 intros (F & J & G & B & (Y & Y1) & _).
 set (ka:=level n). set (t:=sizeV (t0 n)).
 assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 destruct (short_start ka nn a v 0inf 0inf K F J G B) as (rho & k & H & _).
 destruct (lin3e220_path.positive_pair ka a v rho k 0inf g (mk6 *> end_train t h 0inf) K H)
   as (_ & _ & mid & last & _ & _ & _ & _ & L).
 destruct (dv_stop _ _ _ _ _ _ _ _ (train_sizes ka K) (high ka a v K G) Y L)
   as (Z0 & _).
 destruct (scale_room n) as (D1 & E & _).
 pose proof (two_inputs ka a v rho k 0inf g t h 0inf K G
    (Nat.le_trans 1 10 _ ltac:(lia) D1) E Y1 Z0) as I.
 destruct (second_train n _ _ _ _ _ I) as (c & _ & _ & V & _).
 change (p4 0+16*Z.of_nat (depth n)+24<=outputV n a v g) in V.
 pose proof (four_pos 0) as Hpos. clear - Hpos V. lia.
Qed.
Lemma train_limit t z : (t<=z)%nat -> (5<=z)%nat ->
 Z.of_nat (trainMass t)<=4*p4 z.
Proof.
 intros T Z0. pose proof (mass_formula t) as M.
 pose proof (lin3e38_lvk.p4_lin _ Z0) as A. rewrite <-p4_eq in A.
 pose proof (compare_p4 _ _ T). lia.
Qed.
Lemma return_limit z b p q g V : (5<=z)%nat -> (p<=z)%nat -> (q<=z)%nat ->
 Z.of_nat b<=64*p4 z -> Z.of_nat g<=p4 z -> 0<=V ->
 Z.of_nat (count0 z V (massO p b g+trainMass q))<=110*p4 z.
Proof.
 intros T P Q B G U.
 pose proof (train_limit _ _ P T). pose proof (train_limit _ _ Q T).
 pose proof (lin3e38_lvk.p4_lin _ T) as A. rewrite <-p4_eq in A.
 unfold count0,credit,massO,bias,normal,width0. cbn [baseF tlen tc length]. lia.
Qed.
End lin3e225_return.

Module lin3e225_start.
Import lin3e35_kap lin3e20_zone lin3e212_merge lin3e212_short lin3e213_pair lin3e212_edge lin3e115_entry lin3e203_parent lin3e201_apply lin3e216_five
 lin3e216_room lin3e218_return lin3e92_crossz lin3e83_law lin3e37_lean lin3e92_inv lin3e220_merge lin3e38_l1c lin3e221_partial lin3e221_loop
 lin3e38_sz lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma upper_scales n :
 let ka:=level n in let z:=depth n in
 (PK ka+3<=z /\ S (countT ka)<=z /\ height ka<=z /\ sizeV (t0 n)<=z)%nat.
Proof. unfold level,depth,height,sizeM,PEof. lia. Qed.
Lemma small_rem ka i :
 (3<=ka)%nat -> valOK ka i 2 -> capK ka<=tokJ ka i 2 ->
 remT ka i 2<=8*p4 (PK ka).
Proof.
 intros K V C. destruct (remT_range ka K i 2 ltac:(lia)
   ltac:(unfold expOK,valOK in *;lia) C) as (_ & L & _).
 pose proof (regP ka K) as R. rewrite (AP_R _ R) in L.
 pose proof (L_A _ R). rewrite p4_eq. lia.
Qed.
Lemma small_start n a v rho k :
 let ka:=level n in EntryOKb ka a=true -> shortfall ka a v rho k ->
 Z.of_nat (massStart ka a v)<=64*p4 (depth n).
Proof.
 intros ka G (_ & _ & _ & Y & _).
 assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 destruct (tests ka a K G) as (_ & V & C & _).
 pose proof (small_rem _ _ K V C) as R.
 pose proof (OGPE_K ka K) as E.
 pose proof (regP ka K) as P.
 pose proof (L_A _ P) as L. pose proof (n_A _ P) as W.
 destruct (upper_scales n) as (D & T & _). fold ka in D,T.
 pose proof (compare_p4 _ (depth n) (Nat.le_trans _ _ _ (Nat.le_add_r _ _) D)) as A.
 pose proof (compare_p4 _ _ T) as B.
 rewrite <- p4_eq in W,L. unfold countT in B.
 unfold massStart,gainM,lin3e212_edge.margin,lin3e212_merge.debit.
 unfold family. set (x:=remT ka (i6K ka a) 2) in *.
 replace ((AvK ka+1)*x) with (AvK ka*x+x) by (rewrite Z.mul_add_distr_r,Z.mul_1_l;reflexivity).
 clear - E Y B A R W L. lia.
Qed.
End lin3e225_start.
