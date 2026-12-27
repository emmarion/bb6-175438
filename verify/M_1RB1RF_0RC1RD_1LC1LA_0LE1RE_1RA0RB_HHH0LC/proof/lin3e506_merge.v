From L3 Require Import b2_to_r6_sym c0_to_c0_closure d0_to_e12_ret d31_to_e16_pi e115_to_e362_gate e17_to_f74_low e213_to_e220_choice
 e232_to_e493_land e27_to_e28_merge e27_to_xv8_fall e35_to_e702_cancel e39_to_e365_tight e503_to_e538_tests e89_to_e701_range.
From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3b1_jump.
Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3r13_psi.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e35_kap lin3e36_res lin3e212_merge lin3e9_unit lin3e9_inv lin3e93_sweep.
Import lin3r19_jump lin3e35_kap lin3e36_res lin3e20_zone lin3e212_merge lin3e213_pair lin3e115_entry lin3e214_ceiling lin3e104_cst lin3e92_inv
 lin3e27_merge lin3e35_size lin3e212_cost lin3e20_asc lin3e9_unit lin3e9_inv lin3e220_merge lin3e493_land lin3e16_turn lin3e28_free lin3e503_direct
 lin3e32_val lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition lowerMerge ka i j :=
 merge_test (PK ka) (12*Z.of_nat (PK ka)+16) (remT ka i j).
Theorem full_lower_merge ka i j l Xs w r s n :
 (6<=ka)%nat -> (2<=j)%nat -> lowerMerge ka i j -> (2*j+5<=i<=12*ka)%nat ->
 (4100<=w)%nat ->
 let P:=PK ka in let t:=remT ka i j in
 0<=t -> (s<=2*LpN (S P))%N -> 3*Z.of_N s+Z.of_N n=KR P-3*t ->
 Z.of_N (bOf (S P) s)=KR P-4*t ->
 exists rho m, paidM ka i j rho m /\
 Arr l Xs P s n (6*LpN P-4) (trainS P (N.of_nat w) r) -[tm]->+
 mergedM ka l Xs w r rho m.
Proof.
 intros B J F Inx W. assert (K:(3<=ka)%nat) by lia.
 destruct (early_data ka i j B J Inx) as (_ & _ & _ & A).
 intros P t T Hs U Hb.
 unfold bandR in A. apply Z.leb_le in A. fold P t in A.
 pose proof (hhbc_K ka K) as Hh. pose proof (D0_K ka K) as ED.
 fold P in Hh,ED.
 assert (S1 : psi (FO (S P) tE) (LpN (S P) + 1) - psi (FO (S P) tE) 0 +
    Z.of_nat (lin3s3_fdesc.usedEndF (S P) t1) + Z.of_nat (cQ (S P)) < KR P - 4*t).
 { clear - Hh A. lia. }
 assert (S3:0<=2*4^Z.of_nat (S P)-(KR P+Cw (S P) true)+Z.of_N (6*LpN P-6)+4*t<=4^Z.of_nat P)
   by (rewrite ED;lia).
 assert (L6:(6<=6*LpN P-4)%N) by (pose proof (hl_K ka K);unfold P;lia).
 assert (E:Z.of_N (bOf (S P) s)+(6*Z.of_N (LpN P)-4-Z.of_N (6*LpN P-4))=KR P-4*t)
    by (clear - L6 Hb;lia).
 rewrite <-Hb in S1.
 destruct (proj2 (paid_test P s n (6*LpN P-4) (KR P) t (12*Z.of_nat (PK ka)+16)
    ltac:(unfold P,PK,P0K;lia) Hs L6 ltac:(symmetry;exact ED) E S1) F)
    as (q & rho & m & EM).
 destruct (mergeG_bOf (S P) s n (6*LpN P-4) q rho m (KR P) t
   ltac:(replace (S P-1)%nat with P by (clear - L6 P;lia);exact EM)
   ltac:(replace (S P-1)%nat with P by (clear - L6 P;lia);exact E) U)
    as (EP & OG & PE).
 pose proof (bOf_psi _ _ Hs) as X.
 destruct (rho_range (S P) s Hs ltac:(clear - X S1;lia)) as (Top & _).
 cbv zeta in OG,PE. rewrite Top in OG,PE. replace (S P-1)%nat with P in OG,PE by (clear - L6 P;lia).
 cbv zeta in EP,PE. replace (2*S P+2)%nat with (PEof P) in EP by (unfold PEof;lia). subst q.
 destruct (lin3e17_valb.mergeB_ok (S P) s n _ _ _ rho m (N.of_nat w) (ls l (btoks Xs)) r
    EM ltac:(lia)) as (_ & I & Run).
 exists rho,m. split.
 - unfold paidM,billM,sizeM,gainM. fold P t. split;[exact I|]. split.
   + unfold demand,lin3e212_merge.debit.
     rewrite (used_psi (FE (PEof P) tE) rho rho (or_introl eq_refl)
       ltac:(change (rho<=LpN (PEof P)-1)%N;clear - I;lia) (N.le_refl _)).
     rewrite N.sub_diag,PE. reflexivity.
   + split;[exact OG|]. rewrite p4_eq. split.
     * exact (merge_floor P (szPL ka 0 K) t T).
     * pose proof (PZ ka K). pose proof (lZ ka K).
       apply (ceiling P (szPL ka 0 K) t);[unfold P,PK;(clear - H H0 L6 P;lia)|(clear - A L6 P t;lia)].
 - replace (N.to_nat (N.of_nat w-4)) with (w-4)%nat in Run by lia. exact Run.
Qed.
