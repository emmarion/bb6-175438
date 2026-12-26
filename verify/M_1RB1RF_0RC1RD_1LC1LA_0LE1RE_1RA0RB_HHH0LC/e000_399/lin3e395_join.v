From BusyCoq Require BB62 Helper.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3s7_blk lin3e15_psi lin3e17_any lin3e50_sweep lin3e96_ind.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e56_memo lin3e63_step lin3e36_res lin3e109_gh lin3e16_res lin3e21_res lin3e35_hcr lin3e36_resK lin3e72_ind lin3e29_chain lin3e23_seq lin3e65_lock lin3e95_odd lin3e106_ea lin3e77_real lin3e98_inst lin3e109_alt lin3e72_join lin3e76_gap lin3e76_res lin3e109_cst lin3e51_wakef lin3e94_trunc lin3e91_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition wakeCost m Fb0 :=
  let m0:=S m in let l:=seqL m in let ka:=(m0+2)%nat in let p:=lp l in let P0:=P0K ka in
  let nn:=(lin3e63_step.kOf l-i0K ka-1)%nat in
  let Gs:=Z.to_N (cUA (lc l)+zA (lp l) (lc l) (lgA l) (lgB l) (lin3e63_step.kOf l)) in
  let Fbs:=FbQ p (lc l) (KfL p) ka (lgA l) (lgB l) 0 Fb0 (lin3e63_step.kOf l) in
  let q:=(4*p+11)%nat in
  WkGen (Z.to_N (cntZ p (KfL p) Gs Fbs)+3) (cellsW (ZfO m0 l Fb0))
     1 (N.to_nat (gapEnd ka nn 4)) P0 (2*p+5) q +
  gOf ka nn + hOf ka nn.
Theorem measured_join m Fb0 n Gx objs R cf : Nat.even m = true ->
  let m0 := S m in let l := seqL m in
  let ka := (m0 + 2)%nat in let p := lp l in let P0 := P0K ka in let nn := (lin3e63_step.kOf l - i0K ka - 1)%nat in
  let na := nk P0 (dK ka) (G0K ka) nn in let Wa := Wk P0 (dK ka) (G0K ka) nn in
  let V := VO m0 l Fb0 in let q := (4 * p + 11)%nat in let b := Z.of_N (bneed P0) in
  let g := gOf ka nn in let h := hOf ka nn in let I := V - (g - b) in
  (1 <= n)%nat ->
  TrS ka nn n Gx objs R (resN (LOd m0 l Fb0) [(na, Wa)]) cf ->
  exists X n1, okG X /\ length X = S q /\ Ew X = 4 * I + 28 - h + h mod 4 /\
    Z.of_N n1 + Z.of_N (cellsW X) + h mod 4 = wakeCost m Fb0 /\
    progress tm cf (rden (FE (S q) t1, idx X, n1) (Lpin m) ([S0]^^(Z.to_nat (h mod 4)) *> rrOf ka nn n Gx objs R)).
Proof.
  intros Em m0 l ka p P0 nn na Wa V q b g h I Hn1 HI.
  assert (Ho : Nat.odd m0 = true) by (unfold m0; rewrite Nat.odd_succ; exact Em).
  assert (Hm : (1 <= m0)%nat) by (unfold m0; lia).
  pose proof (memo_seq_closed m) as HR. fold l m0 in HR.
  destruct (odd_premises m0 l Hm Ho HR Fb0) as (N4 & G1 & G2 & G3 & G4 & G5 & G6 & _).
  fold ka p P0 nn V q b g h I in N4, G1, G2, G3, G4, G5, G6.
  pose proof HR as (_ & HN & HL & _). destruct (fits_odd m0 l Hm HN HL Ho) as (FT & _).
  assert (Hk : (3 <= ka)%nat) by (unfold ka; lia).
  assert (Hb0 : 0 <= b) by (unfold b; lia).
  destruct (trs_shape ka nn Hk FT n Gx objs R _ cf N4 Hn1 ltac:(fold g; lia) ltac:(fold h; lia) HI) as (Ktop & r0 & -> & HK & HZ).
  set (rr := rrOf ka nn n Gx objs R) in *. fold g h P0 in HZ.
  pose proof (ea_odd_exact m0 l Fb0 Ktop [Tp] r0 (Z.to_nat g) (Z.to_nat h) rr Hm Ho HR) as EC. cbv zeta in EC.
  fold ka P0 nn na Wa p q in EC. fold (VO m0 l Fb0) in EC. fold V in EC.
  assert (Eb : Z.of_nat (N.to_nat (bneed P0)) = b) by (unfold b; lia).
  assert (Egb : Z.of_nat (Z.to_nat g - N.to_nat (bneed P0)) = g - b) by (clear - G1 Hb0 Eb;lia).
  rewrite Egb in EC. rewrite !Z2Nat.id in EC by (clear - G1 G5 Hb0;lia).
  specialize (EC HK eq_refl HZ ltac:(lia)).
  assert (M4 : ((Z.to_nat g - N.to_nat (bneed P0)) mod 4 = 1)%nat).
  { apply Nat2Z.inj. rewrite Nat2Z.inj_mod, Egb. exact G2. }
  specialize (EC M4 G3 G4 ltac:(lia) G6).
  destruct EC as (X & n1 & A0 & A1 & A2 & A3 & Len & A4). exists X, n1. split; [exact A0|]. split; [exact A1|].
  assert (Em4 : Z.of_nat (Z.to_nat h mod 4) = h mod 4) by (rewrite Nat2Z.inj_mod, Z2Nat.id by lia; reflexivity).
  rewrite Em4 in A3,Len. split; [exact A3|]. split.
  { rewrite Len. rewrite Z.sub_add. unfold wakeCost. cbv zeta. reflexivity. }
  replace (Z.to_nat (h mod 4)) with (Z.to_nat h mod 4)%nat by lia.
  unfold Lpin. rewrite <- (leftO m Em). exact A4.
Qed.
