From L3 Require Import b2_to_s3_walk c2_to_c9_glue c4_to_e30_gen c4_to_r14_win d0_to_e18_cycle d18_to_d26_hand d20_to_d32_climb d25_to_s5_absorb e0_to_e0_fastphi
 e15_to_e17_bval e19_to_e29_pass e22_aend_to_aend e22_to_e57_ev e29_to_e55_aoff e9_to_e16_pi r_to_t_count.
From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e17_word lin3e19_can lin3e19_cert lin3z09_word.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3c2_phi lin3c3_marker lin3d25_train lin3d28_dd lin3d31_child
 lin3s7_blk lin3r20_round lin3r20_jumpc lin3e0_fastphi lin3e9_unit lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_law lin3e19_head
 lin3e19_can lin3e19_cert lin3e21_chk lin3e22_climb lin3e22_aend lin3e22_fam lin3e29_stop lin3e13_turn lin3e55_aoff lin3e55_even lin3r14_win.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
(* A switch of head digit accounts for one of the four cells at the
   first marker. In both cases the next window just appends a B. *)
Lemma next_window y j : (1 <= j)%nat -> y mod 4 = 0 -> winOK y j = true -> winOK (4*y+8) (S j) = true.
Proof.
  intros J Y W. destruct j as [|j]; [lia|]. set (u := y/4).
  replace y with (4*u+0) in W |- * by (unfold u; pose proof (N.div_mod y 4 ltac:(lia));lia).
  replace (4*(4*u+0)+8) with (4*(4*u+2)+0) by lia.
  unfold winOK in *. apply andb_prop in W as [Hd Hw]. apply andb_true_intro. split.
  - rewrite (pow4_S (S j)), (pow4_S j), <- !N.Div0.div_div in *.
    assert (four : forall a b, b < 4 -> (4*a+b)/4 = a) by (intros a b H;symmetry;apply (N.div_unique _ _ _ b);lia).
    rewrite !four in * by lia. exact Hd.
  - rewrite !lin3z09_word.lowW_drop in * by lia.
    replace ((4*u+2) mod 4) with 2 by (apply (N.mod_unique _ _ u);lia).
    apply okW_okb. apply (okW_swap _ [] _); [|rewrite app_nil_r;exact (okb_ok _ Hw)|split;discriminate|reflexivity].
    pose proof (NF_lowW (4*u+0) (S j)) as F. rewrite lin3z09_word.lowW_drop in F by lia. exact F.
Qed.
Definition markerB (M p k j : nat) (D : Z) (G g : N) : bool :=
  let y := Z.to_N D in
  Nat.leb 2 k && Nat.leb k j && Nat.leb (2*k + S j) p && Nat.leb j M && (4 * N.of_nat (S M + p) + 7 <=? p4 k) &&
  (0 <=? D)%Z && (8 * p4 (S p) <=? 15 * y) && (y mod 4 =? 0) && (y + 2 <? p4 (S M)) &&
  winOK y j && (1 <=? G) && (4100 <=? g).
Lemma marked M p k j hb D G g :
  (D = Ev (wFresh M) + (Kc (FO M t1) (regN true) - Kc (FO M t1) (regN hb)) - Z.of_N G)%Z ->
  markerB M p k j D G g = true ->
  (1 <= p)%nat /\ freshE M p G g (S M + p + 3)%nat (EvEo p (S M) (Z.of_nat (hdd hb)) (4*D - Z.of_N (6*LpN p-6)))
    (2 + Z.of_N (cellsW (wFresh M)) + Z.of_N G + 4 + Z.of_N (absQ (6*LpN p-4) (dtsN p)))%Z.
Proof.
  intros ED H. unfold markerB in H. cbv zeta in H. set (y := Z.to_N D) in *.
  rewrite <- !andb_assoc, !andb_true_iff, !Nat.leb_le, !N.leb_le, !N.eqb_eq, !N.ltb_lt, Z.leb_le in H.
  destruct H as (K & J & P & JM & Size & H0 & L & H4 & Hi & W & HG & Hg).
  split; [clear - K P;lia|]. intros l rr.
  pose proof (next_window y j ltac:(clear - K J;lia) H4 W) as W'.
  unfold winOK in W,W'. apply andb_prop in W as [D1 B1]. apply andb_prop in W' as [D2 B2].
  apply negb_true_iff, N.eqb_neq in D1,D2. apply okb_ok in B1,B2.
  destruct (fresh_reg M ltac:(clear - K J JM;lia)) as (ER & Hw & Lw & H1).
  assert (HL : 5 <= LpN p) by (apply LpN_ge5; clear - K P; lia).
  pose proof (okW_low y M j ltac:(clear - K J;lia) JM D1 B1 ltac:(pose proof (p4_le k j J) as B; clear - Size B; lia)) as Hok.
  set (X := lowW y M) in *.
  assert (LX : length X = M) by apply lowW_length.
  assert (ET : Z.of_N y = D) by (unfold y; apply Z2N.id; exact H0).
  assert (EvX : Ev X = D).
  { rewrite (Ev_NF X (NF_lowW y M)). pose proof (Tv_lowW y M) as V. fold X in V.
    rewrite H4, N.mod_small in V by (clear - Hi;lia). clearbody X y. clear - V ET;lia. }
  destruct (mark_zero M true hb (wFresh M) X G (N.to_nat (6 * LpN p)) 2 Hw Lw ltac:(clear - K J JM;lia) H1 HG
    ltac:(clear - HL; lia) (NF_lowW _ _) Hok LX ltac:(rewrite EvX; clear - ED; lia))
    as (OK & I & E & n & C & Run).
  pose proof (six_LpN p) as E6.
  assert (Eq : (Ev (X ++ [pD]) - Z.of_N (6*LpN p-4-2) = Z.of_N (4*y+8-2*p4 (S p)))%Z).
  { rewrite E, EvX. clearbody y. clear - ET E6 HL L; lia. }
  assert (At : ClimbAt p (S M) (4*y+8) 0 p (S M) (4*y+8-2*p4 (S p))).
  { clearbody y. unfold ClimbAt. change (p4 0) with 1. split; [clear;lia|]. split; [clear;lia|].
    split; [clear - Hi;rewrite (pow4_S (S M));lia|].
    exists 1,0. clear - L. rewrite (pow4_S (S p)). lia. }
  pose proof (window_end p (S M) k (S j) (4*y+8) (4*y+8-2*p4 (S p)) hb (X ++ [pD]) (6*LpN p-4) n g l rr ltac:(clear - K J;lia) P ltac:(clear - JM;lia) Size
    ltac:(replace (4*y+8) with ((y+2)*4) by (clear;lia); apply N.Div0.mod_mul)
    D2 B2 At ltac:(clearbody y; clear - L; rewrite pow4_S in *; lia) OK
    ltac:(rewrite length_app,LX;cbn [length];clear;lia) I ltac:(clear - HL;lia) Hg Eq) as End.
  apply read_end in End; [rewrite E, EvX in End|clear - K P;lia|clear - K P;lia].
  replace (6*LpN p-4-2) with (6*LpN p-6) in End by (clear;lia).
  replace (Z.of_nat n + Z.of_N (cellsW (X ++ [pD])) + Z.of_N (absQ (6 * LpN p - 4) (dtsN p)) + Z.of_nat (hdd hb))%Z
    with (2 + Z.of_N (cellsW (wFresh M)) + Z.of_N G + 4 + Z.of_N (absQ (6*LpN p-4) (dtsN p)))%Z in End
    by (clear - C;destruct hb;cbn [regN hdd] in *;lia).
  rewrite ER, <- hc_dts. change (dtsN (S p)) with (6*LpF p :: dtsN p).
  cbn [map trainR]. rewrite LpF_eq.
  replace (N.to_nat (6 * LpN p - 4)) with (N.to_nat (6 * LpN p) - 4)%nat in End by (clear;lia).
  eapply registerE_pre; [apply progress_evstep, Run|exact End].
Qed.
Definition frW (M : nat) : list ps := blkFast M (LpF M - 3).
Lemma frW_eq M : frW M = wFresh M.
Proof. unfold frW, wFresh. rewrite blkFast_eq, LpF_eq. reflexivity. Qed.
Record tl := mkTl { tq : nat; tM : nat; tT : Z; tG : N; tS : Z }.
Definition T0F (M : nat) (G : N) : Z := (Ev (frW M) - Z.of_N (G - 2))%Z.
Definition tailF (M q : nat) (G : N) : tl :=
  let E := Ev (frW M) in let S0 := (2 + Z.of_N (cellsW (frW M)))%Z in
  if (T0F M G mod 4 =? 0)%Z then mkTl q M (T0F M G) G S0
  else mkTl (q - 1) (S M) (4 * (E - Z.of_N G) - Z.of_N (6 * LpF (q - 1) - 6)) (6 * LpF (q - 1) - 4) (S0 + Z.of_N G + 4).
Definition qKz (j : nat) : Z := ((2 * 4 ^ Z.of_nat (S (S j)) - 32 - 6 * Z.of_nat j) / 3)%Z.
Lemma qKz_eq j : Z.of_N (qK j) = qKz j.
Proof. unfold qKz. rewrite <- (qK_closed j), Z.mul_comm, Z.div_mul by lia. reflexivity. Qed.
Definition EvEF (M q : nat) (G : N) : Z := let t := tailF M q G in EvEo (tq t) (tM t) 0 (tT t).
Definition cntE (M q : nat) (G : N) : Z :=
  let t := tailF M q G in (tS t + Z.of_N (tG t) + 4 + qKz (tq t - 1))%Z.
Definition arrivesF M q G g := freshE M (q - 1) G g (M + q + 3)%nat (EvEF M q G) (cntE M q G).
Lemma after_marker M q k G g :
  (T0F M G mod 4 =? 0)%Z = false ->
  markerB M (q-1) k k (Ev (frW M) - Z.of_N G) G g = true -> arrivesF M q G g.
Proof.
  intros F H. destruct (marked M (q-1) k k true (Ev (frW M)-Z.of_N G)%Z G g ltac:(rewrite <- frW_eq;ring) H) as [Hq Run].
  unfold arrivesF, EvEF, cntE, tailF. rewrite F. cbn [tM tq tS tT tG].
  change (Z.of_nat (hdd true)) with 0%Z in Run.
  replace (S M + (q - 1) + 3)%nat with (M+q+3)%nat in Run by (clear - Hq;lia).
  rewrite (absQ_G _ _ Hq), !N2Z.inj_add, qKz_eq, <- frW_eq, <- LpF_eq in Run.
  rewrite !Z.add_assoc in Run. exact Run.
Qed.
Lemma direct_window M q k j G g :
  (T0F M G mod 4 =? 0)%Z = true ->
  (2 <= k <= j)%nat -> (2*k+j<=q)%nat -> (j <= M)%nat -> 4*N.of_nat (M+q)+7 <= p4 k ->
  let T := Z.to_N (T0F M G) in
  (0 <= T0F M G)%Z -> 8 * p4 q <= 15 * T -> T < p4 (S M) ->
  winOK T j = true -> 6 <= G -> 4100 <= g -> arrivesF M q G g.
Proof.
  intros F K J Mj Size T H0 L U W HG Hg l rr.
  unfold arrivesF, EvEF, cntE, tailF. rewrite F. cbn [tM tq tS tT tG].
  assert (Hq : (1<=q)%nat) by (clear - K J;lia).
  destruct (fresh_reg M ltac:(clear - K Mj;lia)) as (ER & Hw & Lw & I).
  set (x := T + 2*p4 (S q)).
  assert (W' : winOK x j = true).
  { unfold x. rewrite <- (winOK_mod _ j (S q)) by (clear - J;lia). rewrite N.Div0.mod_add, winOK_mod by (clear - J;lia). exact W. }
  unfold winOK in W'. apply andb_prop in W' as [D B]. apply negb_true_iff, N.eqb_neq in D. apply okb_ok in B.
  assert (H4 : x mod 4 = 0).
  { unfold x. rewrite (pow4_S q). replace (2*(4*p4 q)) with (2*p4 q*4) by (clear;lia). rewrite N.Div0.mod_add.
    apply N2Z.inj. unfold T. rewrite N2Z.inj_mod, Z2N.id by lia. apply Z.eqb_eq in F. exact F. }
  assert (At : ClimbAt q M x 0 q M T).
  { unfold ClimbAt. split; [clear;lia|]. split; [clear;lia|]. split; [exact U|]. exists 1,0.
    change (p4 0) with 1. unfold x. rewrite (pow4_S (S q));ring. }
  pose proof (window_end q M k j x T true _ G 2 g l rr K J Mj Size H4 D B At L Hw Lw I HG Hg
    ltac:(unfold T;rewrite Z2N.id by assumption;unfold T0F;rewrite frW_eq;reflexivity)) as End.
  apply read_end in End; [|exact Hq|clear - K J;lia]. change (Z.of_nat (hdd true)) with 0%Z in End.
  rewrite ER, <- frW_eq. replace (lin3d32_climb.hc (q-1)) with (map N.to_nat (dtsN q))
    by (replace q with (S (q-1)) at 1 by lia; apply hc_dts).
  rewrite (absQ_G q _ Hq), !N2Z.inj_add, qKz_eq, <- frW_eq, Z.add_0_r, !Z.add_assoc in End. exact End.
Qed.
Definition aF (M q : nat) (G : N) : Z :=
  let t := tailF M q G in
  (EvEF M q G + tS t + Z.of_N (tG t) + qKz (tq t - 1) + 2 * Z.of_nat (M + q + 3) + 16)%Z.
Definition lifeF (M q : nat) (G : N) : Z :=
  (EvEF M q G + 2 * Z.of_nat (M + q + 3) + Z.of_N (cellsW (blkFast (M + q + 3) 0)))%Z.
Definition gF (M q : nat) (G g : N) : Z := (Z.of_N g - 4 - lifeF M q G - Z.of_nat (lin3m3_ovf.cOvN (M + q + 3)))%Z.
Definition ovfB (M q : nat) (G g : N) : bool := (lifeF M q G + Z.of_nat (lin3m3_ovf.cOvN (M + q + 3)) + 4 <=? Z.of_N g)%Z.
Local Opaque Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e0_fastphi.LpF.
Theorem offOvf_ok M q G g : arrivesF M q G g -> ovfB M q G g = true ->
  OffOvf M (lin3d32_climb.hc (q - 1)) (M + q + 3) G g (aF M q G) (Z.to_nat (gF M q G g)).
Proof.
  intros H HV l K rr. unfold ovfB in HV. apply Z.leb_le in HV.
  unfold lifeF in HV. rewrite blkFast_eq, lin3m3_ovf.cOvN_eq in HV. fold (gB (M + q + 3) 0) in HV.
  destruct (registerE_ovf _ _ _ _ _ _ _ _ (H (ls l K) rr) HV) as (rho & n & A & Rn).
  exists rho,n. split.
  - rewrite A. unfold cntE,aF. cbv zeta. lia.
  - unfold gF,lifeF. rewrite blkFast_eq, lin3m3_ovf.cOvN_eq. exact Rn.
Qed.
Local Transparent Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e0_fastphi.LpF.
Definition YF (M q : nat) (G g : N) : Z := (EvEF M q G - (Z.of_N g - 4))%Z.
Definition passB (M q j : nat) (G g : N) : bool :=
  passWindow (M + q + 3) j (YF M q G g) g.
Definition wJF (M q : nat) (G g : N) : list ps := lowW (Z.to_N (YF M q G g)) (M + q + 3).
Definition cntF (M q : nat) (G g : N) : Z :=
  let t := tailF M q G in
  (tS t + (Z.of_N (tG t) + 4 + qKz (tq t - 1)) + Z.of_N g + 6 - Z.of_N (cellsW (wJF M q G g)))%Z.
Definition toksF (M q : nat) (G g : N) : list nat :=
  match stk (dg (wJF M q G g)) with
  | s :: K' => lin3c9_glue.c7toks (keyE 0) s ++ (K' ++ [3%nat]) ++ [O; Z.to_nat (cntF M q G g)]
  | [] => []
  end.
Local Opaque Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e0_fastphi.LpF.
Theorem offPass_ok M q jp G g Pm : arrivesF M q G g -> passB M q jp G g = true ->
  debB Pm = true -> (M + q + 3 = S (S Pm))%nat -> (1 <= Pm)%nat ->
  OffPass M (lin3d32_climb.hc (q - 1)) Pm G g (debc Pm) (toksF M q G g).
Proof.
  intros H HPa Hdeb EP HPm l R.
  destruct (registerE_pass _ _ _ _ _ _ l R _ EP HPm Hdeb HPa (H l _))
    as (s & K' & cnt & Es & Ec & Run).
  change (lowW (Z.to_N (EvEF M q G - (Z.of_N g - 4))) (M + q + 3)) with (wJF M q G g) in Es,Ec.
  unfold toksF. rewrite Es.
  replace (Z.to_nat (cntF M q G g)) with cnt by (unfold cntF,cntE in *; cbv zeta in *; lia).
  exact Run.
Qed.
Local Transparent Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e0_fastphi.LpF.
