(* 5 former files, each a module of its old name. *)
From L3 Require lin3e487_gap.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import d0_to_e18_cycle d25_to_s5_absorb e112_to_e216_room e115_to_e211_gate e121_to_e202_path e136_to_e608_balance e15_to_e17_bval
 e17_to_e54_endl e210_to_e690_price e21_to_e196_balance e28_to_e28_merge e33_to_e509_amount e35_to_e702_origin e360_to_e496_extra e361_to_h04_return
 e37_to_e127_toti e38_to_e239_charge e481_to_e597_fixed e481_to_xu7_next e488_to_e607_rise e508_to_e510_size e50_to_e87_run e83_to_e105_model
 e89_to_e701_range e93_to_e191_boundary e9_to_e16_pi r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e363_lower.
Import lin3e35_kap lin3e36_res lin3e212_merge lin3e20_zone lin3e92_inv lin3e220_merge lin3e38_lvk lin3e38_sz lin3e39_sz lin3e104_cst lin3e93_sweep.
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

Module lin3e487_bound.
Import lin3e35_kap lin3e17_law lin3e38_lvk lin3e213_train lin3e361_train lin3e92_inv lin3e480_prices lin3e134_tok lin3e484_both lin3e219_cost
 lin3e115_entry lin3e485_same lin3e364_value lin3e485_clock lin3e220_merge lin3e363_lower lin3e363_upper lin3e220_choice lin3e222_guard lin3e214_end
 lin3e20_zone lin3e487_gap lin3e38_sz lin3e214_ceiling lin3e213_pair lin3e104_cst lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma falls_all ka : (4<=ka)%nat -> short_space (PK ka) (gap_at_six ka) ->
 100*p4 (PK ka)<=signedM ka 10 3 (reserve10 ka) /\ 0<childTest ka 10 3 (reserve10 ka).
Proof.
 intros K S1. assert (H:(3<=ka)%nat) by lia. set (q:=PK ka) in *.
 set (g:=gap_at_six ka) in *.
 pose proof (charge_floor ka 10 H) as T. fold q in T.
 pose proof (price_positive ka K) as P.
 pose proof (return_upper q g S1) as U.
 pose proof (lin3e38_lvk.p4_lin q ltac:(destruct S1;lia)) as X. rewrite <-p4_eq in X.
 pose proof (gap_jump ka K) as D. fold g q in D.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (1920*p4 q) ltac:(lia) D) as M.
 rewrite Z.mul_add_distr_l in M.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (1920*p4 q) ltac:(lia)
   (ltac:(lia):10<=remT ka 10 3)) as L0.
 pose proof (Z.mul_nonneg_nonneg (p4 q) (p4 q) ltac:(lia) ltac:(lia)) as N.
 assert (Y:100*p4 q<=signedM ka 10 3 (reserve10 ka)).
 { unfold signedM. unfold reserve10,start_count. fold g q. pose proof (proj1 (proj2 S1)). lia. }
 split;[exact Y|]. rewrite child_short in Y by exact H. fold q in Y. destruct S1. lia.
Qed.
Lemma reserve_floor ka : (4<=ka)%nat -> short_space (PK ka) (gap_at_six ka) ->
 p4 (sizeM ka)+4<=Z.of_nat (reserve10 ka).
Proof.
 intros A P. assert (H:(3<=ka)%nat) by lia. set (q:=PK ka) in *. set (g:=gap_at_six ka) in *.
 pose proof (train_ledger q g ltac:(destruct P;lia) (kap_K ka H)) as T.
 cbv zeta in T. pose proof (short_value _ _ P) as (_ & _ & _ & U).
 assert (K:charge_at ka 8<=44*p4 q).
 { pose proof (proj2 (rem_amount ka 8 A ltac:(lia))) as [R _].
   pose proof (kr_max ka H). pose proof (lin3e17_law.LpN_Z (PK ka)) as Y0.
   rewrite <-p4_eq,fourS in Y0. unfold charge_at,q. lia. }
 pose proof (A_big _ (proj1 (szPL ka 0 H))) as B. change (1000000<=4^Z.of_nat q) in B.
 rewrite <-p4_eq in B. rewrite fourS in U.
 assert (Y:p4 (sizeM ka)=256*p4 q*p4 q).
 { replace (sizeM ka) with (4+(q+q))%nat by (unfold q,sizeM,PEof;lia).
   rewrite !p4plus. change (p4 4) with 256. ring. }
 
 Local Opaque lin3e83_law.p2 lin3e83_law.uK lin3e83_law.Yq lin3e83_law.cqK lin3e83_law.pK lin3b1_jump.LpN lin3e93_sweep.p4 lin3e35_kap.PK Z.pow lin3e92_inv.remT.
 set (x:=p4 q) in *.
 pose proof (Z.mul_le_mono_nonneg_l _ _ x ltac:(lia) U) as M.
 pose proof (Z.mul_le_mono_nonneg_l _ _ x ltac:(lia) B) as L.
 unfold reserve10,start_count. fold q g. ring_simplify in M. ring_simplify in T. ring_simplify in Y. clear - Y K B M L T. lia.
Qed.
Local Transparent lin3e83_law.p2 lin3e83_law.uK lin3e83_law.Yq lin3e83_law.cqK lin3e83_law.pK lin3b1_jump.LpN lin3e93_sweep.p4 lin3e35_kap.PK Z.pow
 lin3e92_inv.remT.
Lemma test_bound ka : (4<=ka)%nat -> short_space (PK ka) (gap_at_six ka) ->
 4*childTest ka 10 3 (reserve10 ka)<=p4 (sizeM ka).
Proof.
 intros K P. assert (H:(3<=ka)%nat) by lia.
 pose proof (proj2 (linear_price ka 10 3 K ltac:(lia) ltac:(lia) ltac:(unfold expZ;lia))) as R.
 unfold bandR in R. apply Z.leb_le in R.
 pose proof (reserve_floor ka K P) as F.
 pose proof (tight_ceiling (PK ka) (szPL ka 0 H) (remT ka 10 3)
   ltac:(destruct P;lia) ltac:(lia)) as B.
 change (4*billM ka 10 3<5*4^Z.of_nat (sizeM ka)) in B.
 rewrite <-p4_eq in B.
 pose proof (child_short ka 10 3 (reserve10 ka) H) as Y.
 unfold signedM in Y. lia.
Qed.
End lin3e487_bound.

Module lin3e489_prove.
Import List lin3e35_kap lin3e485_clock lin3e222_guard lin3e481_width lin3e28_cert lin3e488_link lin3e482_digits lin3e93_sweep lin3e514_gate lin3e510_size.
Local Open Scope nat_scope.
Theorem child_window ka : 4<=ka -> 4100<=reserve10 ka ->
 (0<childTest ka 10 3 (reserve10 ka))%Z ->
 exists j,winC (child_size ka) (ka+4) j 0
  (Z.to_N (childTest ka 10 3 (reserve10 ka)) mod 4^N.of_nat (S j))=true.
Proof.
 intros K W H. destruct (le_lt_dec 8 ka) as [B|B].
 - assert (D:smallFactor 5 397403750400).
   { split;[exists 79480750080%Z;reflexivity|]. split;[exists 1515975%Z;reflexivity|].
     vm_compute. repeat split;congruence. }
   destruct (factor_window ka 5 _ ltac:(lia) D) as [F T].
   exists (ka+widthR 5-1).
   rewrite (compact_window ka (ka+widthR 5-1) K ltac:(unfold widthR in F |- *;lia) W H).
   unfold arith_test,child_res.
   replace (S (ka+widthR 5-1)) with (ka+widthR 5) by (unfold widthR;lia).
   rewrite (Z.mul_comm 11922112513600 (p4 ka)). exact T.
 - exists (ka+6). rewrite (compact_window _ _ K (fits_digits ka 6 ltac:(lia) ltac:(lia)) W H).
   assert (A:forallb (fun k=>arith_test k (k+6)) (seq 4 4)=true) by (vm_compute;reflexivity).
   rewrite forallb_forall in A. apply A. apply in_seq. lia.
Qed.
End lin3e489_prove.

Module lin3e489_up.
Import lin3r_rules lin3e35_kap lin3m2_ahalf lin3e213_train lin3e361_train lin3e485_same lin3e485_clock lin3e220_merge lin3e213_pair lin3e487_bound
 lin3e489_prove lin3e222_child lin3e222_values lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem climb_fixed ka l Xs t r rho m :
 4<=ka -> 4100<=reserve10 ka -> paidM ka 10 3 rho m ->
 short_space (PK ka) (gap_at_six ka) ->
 (12*p4 (sizeM ka)<=Z.of_nat t)%Z ->
 let w:=reserve10 ka in
 (p4 (sizeM ka)<=Z.of_nat (afterChild ka t))%Z /\
 exists s u, childNumbers ka 10 3 w s u /\
 mergedM ka l Xs w (WOv (sizeM ka) *> [S0]^^t *> r) rho m -[tm]->+
 ascent ka l Xs s u t r.
Proof.
 intros K W P F T w. assert (H:3<=ka) by lia.
 pose proof (proj2 (falls_all ka K F)) as A.
 pose proof (test_bound ka K F) as C. pose proof (four_pos (sizeM ka)).
 destruct (gap_child ka (S (sizeM ka)) t H (le_n _) ltac:(rewrite fourS;lia)) as (L & _ & V).
 split;[exact V|].
 destruct (child_window ka K W A) as (j & Check0).
 assert (Lo:(0<=lin3e222_guard.childTest ka 10 3 w)%Z) by (unfold w;lia).
 destruct (build_child ka 10 3 w rho m (ka+4) j 0 H W P Lo
   (child_edge ka _ Lo ltac:(rewrite <- (proj2 (lin3e222_guard.width_eq ka)),<-p4_eq; unfold w;lia))
   Check0) as (ct & s & inc & Check & Y).
 exists s,(inc+m)%N. split.
 - exact (child_values _ _ _ _ _ _ _ _ _ W P Check Y).
 - exact (climb_child ka rho m w t l Xs r ct s inc Check L).
Qed.
End lin3e489_up.
