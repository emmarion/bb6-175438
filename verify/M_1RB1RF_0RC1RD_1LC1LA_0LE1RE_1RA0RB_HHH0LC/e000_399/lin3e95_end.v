From BusyCoq Require BB62 Helper TM.
From L3 Require lin3m2_ahalf lin3w_episodes lin3w_wipe.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3e21_chk lin3e15_psi lin3e23_seq lin3e65_lock lin3e35_kap lin3e55_off.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e63_step lin3e72_ind lin3e72_join lin3e55_chk lin3e76_num lin3e76_stop lin3e76_gap lin3e76_res lin3e35_hcr lin3e36_res lin3e36_resK lin3e29_chain lin3e16_res lin3e21_res lin3e71_step lin3e9_unit lin3e50_sweep lin3e51_wakef lin3e77_real lin3e95_odd lin3e95_even.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem last_chunk_nums ka nn : 3 <= ka -> fitsK ka nn ->
  let P := P0K ka in let d := dK ka in let G0 := G0K ka in
  (3 * Z.of_nat (rk P d G0 nn) = 2 * Z.of_N (GK ka (i0K ka + nn)) + kcK ka + 2 * Z.of_nat P + 2 /\
   2 * Z.of_nat (nk P d G0 nn) = 3 * Z.of_nat (rk P d G0 nn) - kpZ P (kcK ka))%Z.
Proof.
  intros Hk Hfit P d G0. pose proof Hfit as [H1 _].
  pose proof (resB_ok ka nn Hk Hfit) as HB. fold P d G0 in HB.
  destruct (resB_parts _ _ _ _ _ _ _ _ HB) as (HP & HC & HG0 & Hdiv & Hmax & Hlt & Hwin & Hm & _).
  destruct (resB_e19 _ _ _ _ _ _ _ _ HB (nn - 1) (le_n _)) as (_ & C2 & _).
  replace (S (nn - 1)) with nn in C2 by lia.
  pose proof (res_rho P _ d G0 nn (kcK ka) HP HC HG0 Hdiv Hmax Hlt Hwin nn (le_n _) (regB_Reg _ _ _ _ _ _ _ _ HB nn ltac:(lia))) as R2.
  pose proof (V0_K ka Hk) as EV. fold P in EV. rewrite EV in R2.
  assert (Eg : gk d G0 nn = GK ka (i0K ka + nn)) by (unfold d, G0, G0K; apply (gk_GK ka Hk)).
  rewrite Eg in R2. destruct C2 as (_ & _ & En2 & _).
  split; [lia | exact En2].
Qed.
Theorem gapEnd_closed ka nn cs : 3 <= ka -> fitsK ka nn -> (cs <= 6)%N ->
  (gapEnd ka nn cs + cs = 3 * GK ka (i0K ka + nn) + 9 * N.of_nat (P0K ka) + 29)%N.
Proof.
  intros Hk Hfit Hcs. destruct (last_chunk_nums ka nn Hk Hfit) as [E1 E2]. unfold kpZ in E2.
  pose proof (gapEnd_nat ka nn cs) as EN.
  set (r := rk _ _ _ _) in *. set (n := nk _ _ _ _) in *. set (G := GK _ _) in *. set (g := gapEnd _ _ _) in *. set (kc := kcK ka) in *.
  clearbody r n G g kc. lia.
Qed.
Theorem end_odd_law m0 l Fb0 Ktop W0 r0 g Z : 1 <= m0 -> Nat.odd m0 = true -> RealL m0 l ->
  let P0 := P0K (m0 + 2) in let nn := kOf l - i0K (m0 + 2) - 1 in
  let rhoa := rk P0 (dK (m0 + 2)) (G0K (m0 + 2)) nn in let na := nk P0 (dK (m0 + 2)) (G0K (m0 + 2)) nn in
  let Wa := Wk P0 (dK (m0 + 2)) (G0K (m0 + 2)) nn in
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(4 + (usedF (FE (S P0) tE) rhoa rhoa + lin3m2_ahalf.cOv (S P0) + g)) *> Z ->
  lin3w_wipe.CHr (resN (LOd m0 l Fb0) [(na, Wa)]) Ktop W0 r0 -[tm]->+
  rden (FO (2 * lp l + 5) tE, stOf (2 * lp l + 5) false (idx (ZfO m0 l Fb0)),
        Z.to_N (cntZ (lp l) (KfL (lp l)) (Z.to_N (cUA (lc l) + zA (lp l) (lc l) (lgA l) (lgB l) (kOf l)))
                     (FbQ (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l) 0 Fb0 (kOf l))) + 3)%N
       (LbotO l) ([S0]^^(N.to_nat (gapEnd (m0 + 2) nn 4)) *> fzB P0 ([S0]^^g *> Z)).
Proof.
  intros Hm Ho HR P0 nn rhoa na Wa HK HW HZ.
  destruct (spec_odd m0 l Hm Ho HR Fb0) as (ES & _).
  pose proof (end_odd m0 l Hm Ho HR Fb0 _ _ Ktop W0 r0 g Z ES HK HW (small_le4 _ _) HZ) as X.
  rewrite <- (gapEnd_nat (m0 + 2) nn 4). exact X.
Qed.
Theorem end_even_law m0 l Fb Ktop W0 r0 g Z : 2 <= m0 -> Nat.even m0 = true -> RealL m0 l -> FbReal m0 l Fb ->
  let P0 := P0K (m0 + 2) in let nn := kOf l - i0K (m0 + 2) in
  let rhoa := rk P0 (dK (m0 + 2)) (G0K (m0 + 2)) nn in let na := nk P0 (dK (m0 + 2)) (G0K (m0 + 2)) nn in
  let Wa := Wk P0 (dK (m0 + 2)) (G0K (m0 + 2)) nn in
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(4 + (usedF (FE (S P0) tE) rhoa rhoa + lin3m2_ahalf.cOv (S P0) + g)) *> Z ->
  lin3w_wipe.CHr (resN (LE l Fb) [(na, Wa)]) Ktop W0 r0 -[tm]->+
  rden (FO (S (S (lp l)) + lp l + 3) tE, stOf (S (S (lp l)) + lp l + 3) true (idx (ZfE l Fb)),
        Z.to_N (cntF (S (S (lp l))) (lp l) (G1F (lp l) (ost2 (oE l Fb))) (Fb2F (lp l) (ost3 (oE l Fb)))) + 3)%N
       (LbotE l Fb) ([S0]^^(N.to_nat (gapEnd (m0 + 2) nn 4)) *> fzB P0 ([S0]^^g *> Z)).
Proof.
  intros Hm He HR HF P0 nn rhoa na Wa HK HW HZ.
  destruct (spec_even m0 l Hm He HR Fb HF) as (ES & _).
  pose proof (end_even m0 l Hm He HR Fb _ _ Ktop W0 r0 g Z ES HK HW (small_le4 _ _) HZ) as X.
  rewrite <- (gapEnd_nat (m0 + 2) nn 4). exact X.
Qed.
Theorem gap_odd m0 l : 1 <= m0 -> Nat.odd m0 = true -> RealL m0 l ->
  (gapEnd (m0 + 2) (kOf l - i0K (m0 + 2) - 1) 4 = 3 * GK (m0 + 2) (kOf l - 1) + 18 * N.of_nat (lp l) + 52)%N.
Proof.
  intros Hm Ho HR. pose proof HR as (_ & HN & HL & _). destruct (fits_odd m0 l Hm HN HL Ho) as (FT & _ & EK).
  pose proof (gapEnd_closed (m0 + 2) _ 4%N ltac:(lia) FT ltac:(lia)) as E.
  rewrite (P0K_real m0 l Hm HN HL) in E.
  replace (i0K (m0 + 2) + (kOf l - i0K (m0 + 2) - 1)) with (kOf l - 1) in E by lia. lia.
Qed.
Theorem gap_even m0 l : 2 <= m0 -> Nat.even m0 = true -> RealL m0 l ->
  (gapEnd (m0 + 2) (kOf l - i0K (m0 + 2)) 4 = 3 * GK (m0 + 2) (kOf l) + 18 * N.of_nat (lp l) + 52)%N.
Proof.
  intros Hm He HR. pose proof HR as (_ & HN & HL & _). destruct (fits_even m0 l Hm He HN HL) as (FT & _ & EK & _).
  pose proof (gapEnd_closed (m0 + 2) _ 4%N ltac:(lia) FT ltac:(lia)) as E.
  rewrite (P0K_real m0 l ltac:(lia) HN HL) in E. rewrite EK in E. lia.
Qed.
Definition spec_seq_odd n (He : Nat.even n = true) :=
  spec_odd (S n) (seqL n) (le_n_S 0 n (Nat.le_0_l n)) (eq_trans (Nat.odd_succ n) He) (memo_seq_closed n).
Definition spec_seq_even n (Ho : Nat.odd n = true) :=
  spec_even (S n) (seqL n) (proj1 (n_ev n Ho)) (proj2 (n_ev n Ho)) (memo_seq_closed n).
