(* 5 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure d31_to_e16_pi d40_to_r20_jumpc e106_to_e194_cut e115_to_e362_gate
 e116_to_e208_marker e12_to_e17_bval e17_to_f74_low e197_to_e213_contact e208_to_e371_end e213_to_e220_choice e213_to_e221_partial e26_to_e485_digits
 e30_to_e40_chk e36_to_e78_old e39_to_e365_tight e74_to_e196_spill e83_to_e89_tokj e84_to_zq_form e89_to_e701_range e92_to_e509_factor
 e93_to_e612_life m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e362_place.
Import lin3r_rules lin3r_round lin3k_phi lin3e35_kap lin3e36_res lin3b1_jump lin3e17_val lin3e36_resK lin3e89_pop lin3e12_place lin3e212_merge
 lin3e83_law lin3e9_unit lin3e9_inv lin3e115_entry lin3s3_ret lin3e212_short lin3e362_gate lin3e115_e2 lin3e89_climb lin3e92_inv.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition price10 ka a :=
 let P:=PK ka in
 (KR P-4*remT ka (i6K ka a) 2+(8*Z.of_N (LpN P)-3*Z.of_nat P-4))%Z.
Definition tokens10 ka a :=
 [Z.to_N (tokJ ka (i6K ka a) 2);Z.to_N (tok1 ka (i6K ka a))].
Definition placed10 ka a l w r :=
 walkS l (tokens10 ka a) (N.of_nat (6*Lp (PK ka)+2)) (trainS (PK ka) (N.of_nat w) r).
Theorem place_two ka nn a m w l r :
 3<=ka -> fitsK ka nn -> a+4<=nn -> can_enter ka a ->
 4096<=m -> (Z.of_nat m-1=price10 ka a+Z.of_nat w)%Z ->
 walkS (lin3e212_short.two_more ka a l) [Z.to_N (tok1 ka (i4K ka a))] (N.of_nat (5+m)) r -[tm]->+
 placed10 ka a l w r.
Proof.
 intros K F J (G & V & D) M W.
 pose proof (tok1_ge ka nn K F a ltac:(lia)) as Y.
 set (X:=Z.to_N (tok1 ka (i4K ka a))).
 assert (E:Z.of_N X=tok1 ka (i0K ka+a)) by (unfold X,i4K;lia).
 set (g:=Z.to_nat (tok1 ka (i4K ka a)-2-roomK ka (a+2))).
 assert (L:(Z.of_N X-2=Z.of_nat g+roomK ka (a+2))%Z).
 { unfold g. unfold i4K in *. lia. }
 destruct (frontS ka nn K F a l X (N.of_nat (m+3)) r g J E ltac:(unfold X,i4K;lia) L
   V D ltac:(lia)) as (_ & S1 & Tok & Val & _ & Run).
 fold (i6K ka a) in S1,Tok,Val,Run.
 set (P:=PK ka) in *. set (i:=i6K ka a) in *.
 set (s1:=exS P (Z.to_N (remT ka i 2))) in *.
 set (n1:=exN P (Z.to_N (remT ka i 2))) in *.
 assert (Pl:placeB P s1 (N.of_nat (m+3)-4) = Some (N.of_nat w)).
 { apply placeB_K;[exact K|exact S1|]. unfold price10 in W. fold P i in W. fold P. lia. }
 pose proof (e12_placeB P s1 n1 _ _ (ls l (btoks [Z.to_N (tok1 ka i)])) r
  ltac:(unfold P,PK;(clear - E X Y;lia)) Pl) as R.
 rewrite dts_train in R by (unfold P,PK;lia).
 replace (N.of_nat (m+3)+2)%N with (N.of_nat (5+m)) in Run by (clear;lia).
 eapply progress_trans;[exact Run|].
 unfold placed10,walkS,tokens10,trainS. fold P i. rewrite Nat2N.id.
 change (btoks [Z.to_N (tokJ ka i 2); Z.to_N (tok1 ka i)]) with
   ([2;N.to_nat (Z.to_N (tokJ ka i 2))]++btoks [Z.to_N (tok1 ka i)]).
 rewrite ls_app3. replace (N.to_nat (Z.to_N (tokJ ka i 2))) with
   (6+3*N.to_nat s1+N.to_nat n1) by lia.
 exact R.
Qed.
End lin3e362_place.

Module lin3e362_count.
Import lin3t_round lin3e35_kap lin3b1_jump lin3r20_round lin3e17_law lin3e190_merge lin3e38_lvk lin3e213_train lin3e92_crossz lin3e115_entry
 lin3e219_cost lin3e362_gate lin3e92_inv lin3e362_place lin3e361_train lin3e361_end lin3e361_merge lin3e361_zero lin3e213_contact lin3r13_psi
 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition independent q g :=
 Z.of_nat (trainBill q g)+valueE q g+bias [] (sizeE q) tE.
Lemma counter_exact q g b : short_space q g ->
 Z.of_nat (zerosE q g b)=Z.of_nat b+lin3e213_contact.base (sizeE q)-valueE q g ->
 Z.of_nat (countE q g b)=independent q g /\
 29*p4 (tailSize q)<=independent q g.
Proof.
 intros F B. pose proof (four_pos (S q)). set (z:=p4 (S q)).
 pose proof (proj2 (train_end q g (Z.to_N z) F ltac:(unfold z;lia))) as U.
 pose proof (lin3e38_lvk.p4_lin (tailSize q) ltac:(destruct F;unfold tailSize;lia)) as T.
 rewrite <-p4_eq in T.
 assert (K:29*p4 (tailSize q)<=independent q g).
 { unfold independent,lin3e190_merge.bias,lin3e190_merge.normal. cbn [baseF tlen tc length]. unfold sizeE,tailSize in *. lia. }
 split;[|exact K]. pose proof (four_pos (tailSize q)).
 unfold countE,independent in *. unfold lin3e213_contact.base,psi in B. lia.
Qed.
End lin3e362_count.

Module lin3e362_room.
Import lin3e35_kap lin3e36_res lin3e137_cnt lin3m2_ahalf lin3c3_marker lin3e38_lvk lin3e216_room lin3e213_train lin3e212_merge lin3e83_law lin3e9_inv
 lin3e115_entry lin3e362_gate lin3e362_place lin3e361_train lin3e361_end lin3e361_zero lin3e213_contact lin3e362_count lin3e361_join lin3e360_open
 lin3e359_return lin3e359_end lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition frozen10 m R g b h :=
 let ka:=S m+2 in let q:=PK ka in
 WOv (sizeE q) *> [S0]^^(remainE q g b) *> mk6 *> trainE (next_size (P0K ka)) h R.
End lin3e362_room.

Module lin3e363_lower.
Import lin3e35_kap lin3e36_res lin3e17_law lin3e213_train lin3e212_merge lin3e20_zone lin3e92_crossz lin3e219_cost lin3e92_inv lin3e362_place
 lin3e362_gate lin3e220_merge lin3e38_lvk lin3e38_sz lin3e39_sz lin3e104_cst lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma charge_floor ka i : (3<=ka)%nat ->
 let q:=PK ka in let x:=p4 q in
 4096*(x*x)+1920*x*remT ka i 3-6000*x<=15*billM ka i 3.
Proof.
 intros H q x.
 destruct (szPL ka 0 H) as (R & S1 & _). change (RegSz q) in R. change (ChSz q) in S1.
 pose proof (OG_R _ R) as T. pose proof (OGPE_R _ R).
 pose proof (psiE0_R _ R S1) as U.
 pose proof (L_A _ R). pose proof (A_big _ R). pose proof (n_A _ R).
 unfold billM,lin3e212_merge.debit. fold q. replace (PEof q) with (2*S q+2)%nat by (unfold PEof;lia).
 rewrite U. unfold x. rewrite p4_eq. lia.
Qed.
End lin3e363_lower.

Module lin3e363_upper.
Import lin3t_round lin3e17_any lin3b1_jump lin3r20_round lin3e35_cst lin3e82_word lin3e136_gap lin3e17_val lin3e190_merge lin3e208_marker
 lin3e212_upper lin3e200_size lin3e213_train lin3e214_end lin3e361_train lin3e361_end lin3e361_merge lin3e362_count lin3e38_lvk lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma return_cost q g : short_space q g ->
 let x:=p4 q in let y:=Z.of_nat q in
 Z.of_nat (trainBill q g)<=20*x.
Proof.
 intros (H & L & G) x y.
 pose proof (train_cost (dtsN (S q))) as T. rewrite dtsN_length in T.
 pose proof (sum_bound (S q)) as M. rewrite <-p4_eq in M.
 pose proof (lin3e38_lvk.p4_lin q ltac:(lia)) as A. rewrite <-p4_eq in A.
 destruct (W0_facts q ltac:(lia)) as (_ & W & _).
 unfold trainBill. rewrite cl_P by (discriminate || reflexivity).
 cbn [hc tlen kT tc length]. pose proof (lin3e35_cst.cellsW_le (W0 q)).
 rewrite fourS in G,M. unfold x. lia.
Qed.
Lemma return_upper q g : short_space q g ->
 let x:=p4 q in let y:=Z.of_nat q in
 15*independent q g <=4096*(x*x)+1920*x*(Z.of_nat g+5*y+12).
Proof.
 intros F x y. pose proof (return_cost _ _ F) as U.
 destruct F as (H & L & G).
 destruct (W0_facts q ltac:(lia)) as (_ & _ & _ & _ & _ & W).
 pose proof (cw0_le q ltac:(lia)).
 pose proof (lin3e38_lvk.p4_lin q ltac:(lia)) as A. rewrite <-p4_eq in A.
 rewrite fourS in W. fold x y in W,A,U.
 assert (J:4*x-5*y-10-Z.of_nat g<=shift0 (headI q g)).
 { unfold shift0,headI,y in *. destruct (Nat.even (bres (Ew (W0 q)-Z.of_nat g)));lia. }
 pose proof (Z.mul_le_mono_nonneg_l _ _ x ltac:(lia) J) as K.
 pose proof (trv_formula (S q) (shift0 (headI q g))) as V. fold (tailI q g) in V.
 rewrite fourS in V. fold x in V.
 assert (T:p4 (tailSize q)=4*x*x) by (unfold tailSize;rewrite p4plus,fourS;unfold x;ring).
 unfold independent,valueE. rewrite T.
 unfold lin3e190_merge.bias,lin3e190_merge.normal,sizeE,tailSize. cbn [baseF tlen tc length].
 ring_simplify in K. ring_simplify in V. ring_simplify. unfold y in *. lia.
Qed.
End lin3e363_upper.
