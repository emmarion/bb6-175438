(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk b2_to_s4_sim c1_to_s8_bor c2_to_c9_glue c4_to_e30_gen c4_to_r14_win c6_to_z09_h2 c7_to_e531_head d0_to_e18_cycle
 d18_to_d26_hand d25_to_e24_law_p1 d25_to_s5_absorb d27_to_s14_ffast e0_to_e0_fastphi e108_to_xv8_fall e12_to_e12_place e15_to_e17_bval e1b_to_e1b_sim8 e47_to_s17_sim e4_to_s17_fast
 e9_to_e16_pi m3_to_s6_dd r2_to_r6_sym r_to_t_count s14_to_zh_engine z09_to_zh_pack.
From L3 Require lin3e16_child.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3z09_crossy.
(* Cross uses the general landing law. Twelve low digits suffice in both opening scripts. *)
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_fast lin3r8_sym lin3r8_tab lin3s3_ret lin3s3_fdesc lin3r15_cont lin3r20_jumpc
 lin3s7_blk lin3e9_unit lin3e9_inv lin3e15_ucls lin3e15_cross lin3e15_inst lin3s10_lm lin3s11_tape lin3s11_frame lin3s14_ltape lin3s17_cross lin3s17_fast
 lin3c7_cross lin3z09_reg lin3z09_kern.
Set Warnings "-abstract-large-number".
Local Open Scope N_scope.
Record cK := mkCK { kA : Z; kK : Z; kW : Z; kL1 : Z; kL0 : Z; kS1t : N; kS1f : N; kS0t : N; kS0f : N; kSc : N }.
Definition mkK (P : nat) (A K : Z) : cK :=
  mkCK A K (4 ^ Z.of_nat (S P))%Z (2 * Z.of_nat (S P))%Z (2 * Z.of_nat P)%Z
    (offR (FO (S P) t1) (regN true)) (offR (FO (S P) t1) (regN false)) (offR (FO P t1) (regN true)) (offR (FO P t1) (regN false)) (scN P).
Definition idY (E : Z) (c L : _) : N := dv3 (Z.to_N (E + Z.of_N c + L)).
Lemma idY_eq E c L : idY E c L = Z.to_N (E + Z.of_N c + L) / 3.
Proof. apply dv3_eq. Qed.
Definition s1Y (k : cK) (c : ucl) (Yh : Z) (cu : N) (hb : bool) : N :=
  idY (4 * Yh + uAl c) (cu + cellsW (uvo c)) (kL1 k) + (if hb then kS1t k else kS1f k).
Definition n1Y (k : cK) (c : ucl) (Yh : Z) (cu : N) (hb : bool) : N :=
  3 * (kSc k - (idY Yh (cu + cellsW (uvi c)) (kL0 k) + (if hb then kS0t k else kS0f k))) + 2 + udc c.
Definition YhY (k : cK) (Y0 : Z) (hb : bool) : Z := if hb then (Y0 - kW k)%Z else Y0.
Lemma YhY_ok P A K r hb : YhY (mkK P A K) (A - 4 * Z.of_N (r / 4))%Z hb = YhOf A P r hb.
Proof. unfold YhY, YhOf, mkK. cbn [kW]. destruct hb; [reflexivity|]. rewrite Z.sub_0_r. reflexivity. Qed.
Lemma K_s1 P r c cu hb A K : s1Y (mkK P A K) c (YhY (mkK P A K) (A - 4 * Z.of_N (r / 4))%Z hb) cu hb = exSf c P (YhOf A P r hb) cu hb.
Proof. rewrite YhY_ok. unfold s1Y, exSf, stOf. rewrite idY_eq. unfold idxF, mkK. cbn [kL1 kS1t kS1f]. destruct hb; reflexivity. Qed.
Lemma K_n1 P r c cu hb A K : n1Y (mkK P A K) c (YhY (mkK P A K) (A - 4 * Z.of_N (r / 4))%Z hb) cu hb = exNf c P (YhOf A P r hb) cu hb.
Proof. rewrite YhY_ok. unfold n1Y, exNf, stOf. rewrite idY_eq. unfold idxF, mkK. cbn [kL0 kS0t kS0f kSc]. destruct hb; reflexivity. Qed.

Definition low12 (a : Z) := Z.land a (Z.ones 26).
Lemma low12_eq a : low12 a = (a mod mZ 12)%Z.
Proof. unfold low12. rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma short12 a c P r : WokG (low12 a) c P 12 r = WokG a c P 12 r.
Proof.
  rewrite low12_eq. unfold WokG.
  replace ((a mod mZ 12 + uD c - (r - r mod 4)) mod mZ 12)%Z
     with ((a + uD c - (r - r mod 4)) mod mZ 12)%Z; [reflexivity|].
  rewrite (Zminus_mod (a + uD c)), (Zminus_mod (a mod mZ 12 + uD c)), Z.add_mod_idemp_l by (pose proof (mZ_pos 12); lia). reflexivity.
Qed.
Fixpoint firstLandY P (cs:list ucl) (k:cK) (r:N) : option (ucl * N * bool) :=
  match cs with
  | [] => None
  | c :: cs' =>
    let Y := (kA k - (Z.of_N r - Z.of_N (ub c)) + uD c)%Z in
    if WokG (low12 (kA k)) c P 12 (low12 (Z.of_N r)) && (RloG c P <=? r) && (0 <=? Y)%Z && (Y <? 2 * kW k)%Z then
      let Yn := Z.to_N (kA k - 4 * Z.of_N (N.shiftr r 2) + uD c) in
      Some (c, cellsW (firstn (P - length (uvi c)) (lowWL Yn P)), (kW k <=? Z.of_N Yn)%Z)
    else firstLandY P cs' k r
  end.
Lemma shr4 r : N.shiftr r 2 = r / 4.
Proof. rewrite N.shiftr_div_pow2. reflexivity. Qed.
Lemma firstLandY_ok P r : forall cs c cu hb,
  firstLandY P cs (mkK P (AP P) (KR P)) r = Some (c, cu, hb) ->
  In c cs /\ exists u, LandW c P r u hb /\ cu = cellsW u.
Proof.
  induction cs as [|a cs IH]; intros c cu hb H; cbn [firstLandY kA kW] in H; [discriminate|].
  match type of H with context [if ?b then _ else _] => destruct b eqn:E end.
  - injection H as <- <- <-. split; [left; reflexivity|].
    apply andb_prop in E as [E H2]. apply andb_prop in E as [E H1]. apply andb_prop in E as [E H0].
    apply Z.ltb_lt in H2. apply Z.leb_le in H1. apply N.leb_le in H0.
    rewrite short12, low12_eq in E.
    pose proof (WokG_word _ _ _ _ r E eq_refl ltac:(split; [lia|split; [exact H1|exact H2]])) as W.
    cbv zeta in W. rewrite lowWL_eq. unfold Y1 in W. rewrite <- shr4 in W.
    assert (Eq : forall x y, (Z.of_N x <=? Z.of_N y)%Z = (x <=? y)).
    { clear. intros x y. destruct (Z.leb_spec (Z.of_N x) (Z.of_N y)), (N.leb_spec x y); [reflexivity|lia|lia|reflexivity]. }
    rewrite <- Eq, N2Z.inj_pow, nat_N_Z in W.
    eexists. split; [exact W|reflexivity].
  - destruct (IH c cu hb H) as [I W]. split; [right; exact I|exact W].
Qed.

Fixpoint crossRY (P : nat) (cs : list ucl) (k : cK) (R L : list run) (s n G r : N) {struct R} : crossRes :=
  match R with
  | (S1, m) :: (S0, G2) :: R' =>
    if (m =? 6) && (4096 <=? G2) then
      let Y0 := (kA k - 4 * Z.of_N (N.shiftr r 2))%Z in
      match firstLandY P cs k r with
      | Some (c, cu, hb) =>
        let Yh := YhY k Y0 hb in
        let s1 := s1Y k c Yh cu hb in let n1 := n1Y k c Yh cu hb in
        let L1 := stackN [2; 6 + 3 * s + n] ++ L in
        let rn := (Z.of_N G2 - 4 + 4 * Z.of_N r - kK k)%Z in
        if (0 <=? rn)%Z then
          let '(k0, L', s', n', G', R'') := crossRY P cs k R' L1 s1 n1 (G2 - ue c) (Z.to_N rn) in
          (S k0, L', s', n', G', R'')
        else (1%nat, L1, s1, n1, G2 - ue c, R')
      | None => (O, L, s, n, G, R)
      end
    else (O, L, s, n, G, R)
  | _ => (O, L, s, n, G, R)
  end.

Theorem crossRY_sound cs P : clsOK cs -> (1 <= P)%nat -> forall R L s n G r k L' s' n' G' R'',
  s <= 2 * LpN (S P) -> (Z.of_N G - Z.of_N (bOf (S P) s) = Z.of_N r)%Z ->
  crossRY P cs (mkK P (AP P) (KR P)) R L s n G r = (k, L', s', n', G', R'') ->
  s' <= 2 * LpN (S P) /\
  forall zl zr,
    cfgR (den L zl) (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> den R zr) -[tm]->*
    cfgR (den L' zl) (N.to_nat n') (enc (phiO (S P) (N.to_nat s'))) (tc t1 *> [S0]^^(N.to_nat G') *> den R'' zr).
Proof.
  intros Hcs HP.
  assert (Stop : forall R L s n G k L' s' n' G' R'', s <= 2 * LpN (S P) ->
            (O, L, s, n, G, R) = (k, L', s', n', G', R'') ->
            s' <= 2 * LpN (S P) /\ forall zl zr,
              cfgR (den L zl) (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> den R zr) -[tm]->*
              cfgR (den L' zl) (N.to_nat n') (enc (phiO (S P) (N.to_nat s'))) (tc t1 *> [S0]^^(N.to_nat G') *> den R'' zr)).
  { intros R L s n G k L' s' n' G' R'' Hs E. injection E as <- <- <- <- <- <-. split; [exact Hs|].
    intros zl zr. apply evstep_refl. }
  fix IH 1. intros R L s n G r k L' s' n' G' R'' Hs Hr.
  destruct R as [|[b1 m] R1]; [apply Stop; exact Hs|].
  destruct b1; [apply Stop; exact Hs|].
  destruct R1 as [|[b2 G2] R']; [apply Stop; exact Hs|].
  destruct b2; [|apply Stop; exact Hs].
  cbn [crossRY kA kK].
  destruct ((m =? 6) && (4096 <=? G2)) eqn:Eb; [|apply Stop; exact Hs].
  apply andb_prop in Eb as [Em HG2]. apply N.eqb_eq in Em. subst m. apply N.leb_le in HG2.
  cbv zeta.
  destruct (firstLandY P cs (mkK P (AP P) (KR P)) r) as [[[c cu] hb]|] eqn:EL; [|apply Stop; exact Hs].
  destruct (firstLandY_ok P r cs _ _ _ EL) as (Hin & u & HL & Ecu).
  destruct (Hcs c Hin) as (Hok & Hue & Hrun).
  assert (Hb : bOf (S P) s <= G) by lia.
  assert (Er : G - bOf (S P) s = r) by lia.
  rewrite <- Er in HL.
  assert (U := fun l0 rr => eG_unit_w c Hok Hrun P HP s n G G2 l0 rr u hb Hs Hb HL HG2).
  cbv zeta in U. rewrite Er in U, HL.
  destruct (exit_fast c P r u hb Hok HL) as [ES EN]. rewrite ES, EN in U.
  change (kA (mkK P (AP P) (KR P))) with (AP P). change (kK (mkK P (AP P) (KR P))) with (KR P). rewrite shr4.
  rewrite (K_s1 P r c cu hb), (K_n1 P r c cu hb), Ecu by reflexivity.
  set (s1 := exSf c P (YhOf (AP P) P r hb) (cellsW u) hb) in *.
  set (n1 := exNf c P (YhOf (AP P) P r hb) (cellsW u) hb) in *.
  destruct (U 0inf 0inf) as (Hs1 & _ & _ & HR & _).
  assert (Run1 : forall zl zr,
    cfgR (den L zl) (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> den ((S1, 6) :: (S0, G2) :: R') zr) -[tm]->*
    cfgR (den (stackN [2; 6 + 3 * s + n] ++ L) zl) (N.to_nat n1) (enc (phiO (S P) (N.to_nat s1)))
         (tc t1 *> [S0]^^(N.to_nat (G2 - ue c)) *> den R' zr)).
  { intros zl zr. destruct (U (den L zl) (den R' zr)) as (_ & _ & _ & _ & Run1).
    rewrite stackN_den. cbn [map den].
    replace (N.to_nat (6 + 3 * s + n)) with (6 + 3 * N.to_nat s + N.to_nat n)%nat by lia.
    exact Run1. }
  destruct (Z.leb_spec 0 (Z.of_N G2 - 4 + 4 * Z.of_N r - KR P)) as [Hrn|Hrn].
  - destruct (crossRY P cs (mkK P (AP P) (KR P)) R' (stackN [2; 6 + 3 * s + n] ++ L) s1 n1 (G2 - ue c)
               (Z.to_N (Z.of_N G2 - 4 + 4 * Z.of_N r - KR P))) as [[[[[k1 L1] s2] n2] G1] R1] eqn:ER.
    intro E. injection E as <- <- <- <- <- <-.
    assert (Hinv : (Z.of_N (G2 - ue c) - Z.of_N (bOf (S P) s1) = Z.of_N (Z.to_N (Z.of_N G2 - 4 + 4 * Z.of_N r - KR P)))%Z) by lia.
    destruct (IH R' _ _ _ _ _ _ _ _ _ _ _ Hs1 Hinv ER) as (Hs' & Run2).
    split; [exact Hs'|]. intros zl zr. eapply evstep_trans; [apply Run1|apply Run2].
  - intro E. injection E as <- <- <- <- <- <-. split; [exact Hs1|]. exact Run1.
Qed.

(* ---------- the arrival register and the first budget ---------- *)
Definition bOfY (q : nat) (s : N) : N := usedWQY (FO q t1) s s + N.of_nat (cQ q).
Lemma bOfY_eq q s : bOfY q s = bOf q s.
Proof.
  unfold bOfY, bOf. rewrite lin3s9_fresh.usedEnd0, usedWQY_eq, lin3s5_vdesc.usedWQ_eq, lin3s4_traing.usedW_eq.
  cbn [N.of_nat]. rewrite N.add_0_r. reflexivity.
Qed.
Definition outCfgY (P : nat) (L : list run) (s n G : N) (R : list run) (Z : list titem) : lscfg :=
  ((outY L n (lin3e1b_fastphi2.phiONW2 (S P) s) t1 ((S0, G) :: R), Z), []).
Lemma outCfgY_eq P L s n G R Z : outCfgY P L s n G R Z = outCfg P L s n G R Z.
Proof. unfold outCfgY, outCfg. rewrite outY_eq. reflexivity. Qed.
Definition crossMoveY (x : lscfg) : option (lscfg * nat) :=
  match lin3s17_cross.canonArrS x with
  | Some (S P, s, n, G, L0, Rt, Z) =>
    if ((1 <=? P)%nat && hasMarker Rt && (s <=? 2 * LpN (S P)))%bool then
      let b := bOfY (S P) s in
      if b <=? G then
        let '(k, L', s', n', G', R'') := crossRY P allcls (mkK P (APf P) (KUf P)) Rt L0 s n G (G - b) in
        match k with O => None | S _ => Some (outCfgY P L' s' n' G' R'' Z, k) end
      else None
    else None
  | _ => None
  end.

Theorem crossMoveY_sound x y k : crossMoveY x = Some (y, k) -> sdenL x -[tm]->* sdenL y.
Proof.
  unfold crossMoveY. destruct (canonArrS x) as [[[[[[[q s] n] G] L0] Rt] Z]|] eqn:EA; [|discriminate].
  destruct q as [|P]; [discriminate|].
  destruct ((1 <=? P)%nat && hasMarker Rt && (s <=? 2 * LpN (S P)))%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [Eb Hs]. apply andb_prop in Eb as [HP _].
  apply Nat.leb_le in HP. apply N.leb_le in Hs. cbv zeta.
  rewrite bOfY_eq, (APf_eq P HP), (KUf_eq P HP).
  destruct (N.leb_spec (bOf (S P) s) G) as [Hb|]; [|discriminate].
  destruct (crossRY P allcls (mkK P (AP P) (KR P)) Rt L0 s n G (G - bOf (S P) s)) as [[[[[k1 L1] s1] n1] G1] R1] eqn:ER.
  destruct k1 as [|k1]; [discriminate|]. intro H. injection H as <- <-.
  assert (Hinv : (Z.of_N G - Z.of_N (bOf (S P) s) = Z.of_N (G - bOf (S P) s))%Z) by lia.
  destruct (crossRY_sound allcls P allcls_ok HP _ _ _ _ _ _ _ _ _ _ _ _ Hs Hinv ER) as (_ & Run).
  rewrite (canonArrS_den _ _ _ _ _ _ _ _ EA), outCfgY_eq, outCfg_den. apply Run.
Qed.
End lin3z09_crossy.

Module lin3z09_fd.
(* The first step leaves a fresh register.  From then on, descending
   one level costs exactly the difference of successive UKg values. *)
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast
 lin3s3_ret lin3s3_fdesc lin3s10_lm lin3s11_tape lin3s11_frame lin3s14_ltape
 lin3s14_lmove lin3e9_unit lin3e24_end lin3e24_law lin3e24_coord lin3e108_end lin3z09_crossy.
Local Open Scope N_scope.

Lemma level_cost q T s : (2 <= q)%nat -> (T = tE \/ T = t1) ->
  flevel q T s (bOf q s) = Some (bOf q s).
Proof.
  intros Hq HT. rewrite <- (flevel_bOf q s _ Hq (N.le_refl _)).
  destruct (lin3s9_fresh.round_fresh (q - 1) T HT ltac:(lia)) as (Y & T' & E).
  destruct (lin3s9_fresh.round_fresh (q - 1) t1 (or_intror eq_refl) ltac:(lia)) as (Y1 & T1 & E1).
  unfold flevel. rewrite E, E1, !lin3s9_fresh.usedEnd0.
  assert (U : usedFN (FO q T) s s = usedFN (FO q t1) s s).
  { unfold usedFN, cellsFN. cbn [phiFN fst snd]. lia. }
  rewrite U. reflexivity.
Qed.

Definition cost p h s := bOfY (S p) s +
  Z.to_N (lin3s9_uo.UoQ p + lin3s6_kd.KdC p - (lin3s9_uo.UoQ h + lin3s6_kd.KdC h)).
Lemma cost_eq p h s : cost p h s = bOf (S p) s + Z.to_N (UKg p - UKg h).
Proof. unfold cost. rewrite bOfY_eq, !lin3s9_uo.UoQ_eq, !UKg_C. reflexivity. Qed.
Lemma cost_next p h s : (1 <= h <= p)%nat ->
  cost (S p) h s = bOf (S (S p)) s + cost p h (freshN (S p)).
Proof.
  intros H. rewrite !cost_eq.
  pose proof (UKg_le h (proj1 H) (p-h)) as L. replace (h+(p-h))%nat with p in L by lia.
  pose proof (bOf_UO p (freshN (S p)) ltac:(lia) (fresh_le _)) as E.
  rewrite UO_fresh in E. unfold UKg in *. rewrite (Kd_S p ltac:(lia)). lia.
Qed.

Definition start q s n l T r :=
  cfgR l (N.to_nat n) (enc (phiO q (N.to_nat s))) (tc T *> r).
Lemma shed p T s n l r : (1 <= p)%nat -> (T = tE \/ T = t1) -> s <= 2 * LpN (S p) ->
  start (S p) s n l T ([S0]^^(N.to_nat (bOf (S p) s)) *> r) -[tm]->*
  start p (freshN p) 2 (ls l [2%nat; N.to_nat (6 + 3*s + n)]) T r.
Proof.
  intros H HT Hs. unfold start, freshN, lin3d44_partial.fresh. rewrite Nat2N.id.
  destruct (flevel_spec (S p) T s _ _ l (N.to_nat n) r HT ltac:(lia) Hs
              (level_cost (S p) T s ltac:(lia) HT)) as [_ Run].
  rewrite N.sub_diag in Run. replace (S p-1)%nat with p in Run by lia.
  replace (N.to_nat (6 + 3*s + n)) with (6 + 3*N.to_nat s + N.to_nat n)%nat by lia.
  exact Run.
Qed.
Definition labels p h s n := toksN (S h) (p - h) ++ [2; 6 + 3*s + n].
Theorem descend p : forall h T s n l r, (1 <= h <= p)%nat ->
  (T = tE \/ T = t1) -> s <= 2 * LpN (S p) ->
  start (S p) s n l T ([S0]^^(N.to_nat (cost p h s)) *> r) -[tm]->*
  start h (freshN h) 2 (ls l (map N.to_nat (labels p h s n))) T r.
Proof.
  induction p as [|p IH]; intros h T s n l r H HT Hs; [lia|].
  destruct (Nat.eq_dec h (S p)) as [->|Hne].
  - unfold labels. rewrite Nat.sub_diag, cost_eq, Z.sub_diag, N.add_0_r.
    apply shed; [lia|exact HT|exact Hs].
  - rewrite (cost_next p h s ltac:(lia)), N2Nat.inj_add, zeros_add.
    eapply evstep_trans; [apply shed; [lia|exact HT|exact Hs]|].
    unfold labels. replace (S p-h)%nat with (p-h+1)%nat by lia.
    rewrite toksN_add. replace (S h+(p-h))%nat with (S p) by lia.
    rewrite map_app, ls_app3.
    replace (toksN (S h) (p-h) ++ toksN (S p) 1)
      with (labels p h (freshN (S p)) 2).
    + apply IH; [lia|exact HT|apply fresh_le].
    + unfold labels. cbn [toksN]. replace (6 + 3 * freshN (S p) + 2) with (tok (S p)).
      * reflexivity.
      * rewrite tok_eq, fresh_block, LpN_eq. lia.
Qed.

(* Check the gap once. The right stack is allowed to continue after the
   exposed runs.  An empty right tape gives an unlimited blank gap. *)
Definition spend p h s (R : list run) (Z : list titem) :=
  match R, Z with
  | [], [] => Some []
  | (S0,G) :: R', _ =>
      let d := cost p h s in
      if d <=? G then Some (pushm S0 (G-d) R') else None
  | _, _ => None
  end.
Lemma spend_ok p h s R Z R' : spend p h s R Z = Some R' ->
  den (R ++ matI Z) 0inf = [S0]^^(N.to_nat (cost p h s)) *> den (R' ++ matI Z) 0inf.
Proof.
  destruct R as [|[[] G] R]; [| |discriminate].
  - destruct Z; [|discriminate]. injection 1 as <-. symmetry. apply zeros_inf.
  - cbn [spend]. destruct (N.leb_spec (cost p h s) G); [|discriminate].
    injection 1 as <-. rewrite !den_app, pushm_den, <- zeros_add. cbn [den].
    replace (N.to_nat (cost p h s) + N.to_nat (G-cost p h s))%nat with (N.to_nat G) by lia.
    reflexivity.
Qed.

(* When writing out all tokens, multiply by four each time to share
   the previous binary number instead of recomputing each power. *)
Fixpoint toksF (t : N) (m : nat) (X : list run) : list run :=
  match m with O => X | S m' => (S0, 1) :: (S1, 2) :: (S0, 1) :: (S1, t) :: toksF (N.double (N.double t)) m' X end.
Lemma tok_dbl a : N.double (N.double (tok a)) = tok (S a).
Proof.
  unfold tok. rewrite !N.shiftl_1_l. replace (N.of_nat (2 * S a + 3)) with (N.succ (N.succ (N.of_nat (2 * a + 3)))) by lia.
  rewrite !N.pow_succ_r', !N.double_spec. lia.
Qed.
Lemma toksF_eq m : forall a X, toksF (tok a) m X = stackN (toksN a m) ++ X.
Proof. induction m as [|m IH]; intros a X; [reflexivity|]. cbn [toksF toksN stackN app]. rewrite tok_dbl, IH. reflexivity. Qed.

(* Keep the next pair of tokens available in either representation. *)
Definition mark (packed : bool) p h s n L ZL :=
  let L0 := stackN [2; 6 + 3*s + n] ++ L in
  match (p-h)%nat with
  | O => (L0, ZL)
  | S m => if packed then
             (stackN [2; tok (S h)], LTok (S (S h)) m :: LRuns L0 :: ZL)
           else (toksF (tok (S h)) (S m) L0, ZL)
  end.
Lemma mark_ok packed p h s n L ZL L' ZL' :
  mark packed p h s n L ZL = (L',ZL') ->
  L' ++ matL ZL' = stackN (labels p h s n) ++ (L ++ matL ZL).
Proof.
  unfold mark, labels. rewrite stackN_app. destruct (p-h)%nat as [|m].
  - injection 1 as <- <-. rewrite <- app_assoc. reflexivity.
  - destruct packed.
    + injection 1 as <- <-. cbn [matL]. rewrite <- app_assoc. reflexivity.
    + rewrite toksF_eq. injection 1 as <- <-. cbn [app]. rewrite <- !app_assoc. reflexivity.
Qed.

Definition move (packed : bool) (target : nat -> nat) (x : lscfg) : option (lscfg * nat) :=
  let '((c,Z),ZL) := x in
  match mklmv c with
  | Some v =>
    match vdec v with
    | Some (FO (S p) _, s) =>
      let h := target p in
      if (1 <=? h)%nat && (h <=? p)%nat &&
         (tail_eqb (vT v) tE || tail_eqb (vT v) t1) &&
         (s <=? 2 * lin3e0_fastphi.LpF (S p)) && list_nat_eqb (vDg v) (phiOF (S p) s) then
        match spend p h s (vR v) Z with
        | Some R' =>
          let '(L',ZL') := mark packed p h s (vn v) (vL0 v) ZL in
          Some (((lm_out L' 2 (enc (phiOF h (lin3s9_fresh.sF h))) (vT v) R',Z),ZL'), S (p-h))
        | None => None
        end
      else None
    | _ => None
    end
  | None => None
  end.
Lemma move_sound packed target x y k : move packed target x = Some (y,k) -> sdenL x -[tm]->* sdenL y.
Proof.
  destruct x as [[c Z] ZL]. unfold move.
  destruct (mklmv c) as [v|] eqn:Ev; [|discriminate].
  destruct v as [n L0 Dg T R']. lmred.
  destruct (lin3e0_sim7.decodeW Dg T) as [[[q T'|[|p] T'|q|q] s]|]; try discriminate.
  cbv zeta. set (h := target p).
  destruct (_ && _)%bool eqn:H; [|discriminate].
  apply andb_prop in H as [H ED]. apply andb_prop in H as [H HS]. apply andb_prop in H as [H HT].
  apply andb_prop in H as [HH HP].
  apply list_nat_eqb_eq in ED. apply N.leb_le in HS. rewrite lin3e0_fastphi.LpF_eq in HS.
  apply lin3s9_fresh.tail_or in HT. apply Nat.leb_le in HP, HH.
  destruct (spend p h s R' Z) as [R2|] eqn:B; [|discriminate].
  destruct (mark packed p h s n L0 ZL) as [L2 ZL2] eqn:M. injection 1 as <- <-.
  cbn [sdenL sden].
  rewrite <- lin3s15_child.lm_out_appL. rewrite lm_out_app. cbn [appR appL].
  rewrite (readV_frame _ _ _ _ Ev). unfold vX. cbn [vn vL0 vDg vT vR].
  rewrite lm_out_den, (mark_ok _ _ _ _ _ _ _ _ _ M), stackN_den, (spend_ok _ _ _ _ _ _ B).
  assert (E : lin3s9_fresh.sF h = freshN h).
  { unfold lin3s9_fresh.sF, freshN, lin3d44_partial.fresh. rewrite LpN_eq. lia. }
  rewrite ED, E, <- (N2Nat.id s) at 1.
  rewrite <- (N2Nat.id (freshN h)), !phiOF_eq.
  exact (descend p h T s n _ _ (conj HH HP) HT HS).
Qed.
End lin3z09_fd.

Module lin3z09_child.
Import lin3s5_child lin3d31_child lin3s7_blk lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s10_core lin3s10_lm
 lin3s7_cells lin3s7_child lin3s8_bor lin3m3_child lin3s11_tape lin3r13_tlaw lin3r14_win lin3r14_train lin3s11_train lin3s15_child lin3s14_ltape
 lin3z09_kern lin3z09_win lin3z09_reg.
Local Open Scope N_scope.
Lemma gC_LpN j : gC j = 6 * LpN j.
Proof.
  unfold gC. rewrite N.shiftl_1_l. pose proof (gap_pow j) as H. lia.
Qed.
(* The last register gap is six. Both individual steps and the
   compressed train end with the same finalStep. *)
Fixpoint childGaps j := match j with O => [] | S m => gC m :: childGaps m end.
Lemma childGaps_eq j : childGaps (S j)=lin3d31_child.gapsN j++[6].
Proof. induction j;[reflexivity|]. rewrite gapsN_S. cbn [app]. now rewrite <- IHj. Qed.
Definition chainOK j P s G acc r i := exists cs fin,
 chainb P s G (childGaps j) cs fin=Some r /\ acc+chainIncN cs fin=i.
Lemma chain_prepend j P s G acc r i k gc u Q t H :
 stepb P s G (gC j) (k,gc,u,Q,t)=Some H ->
 chainOK j Q t H (acc+stepIncN (k,gc,u,Q,t)) r i -> chainOK (S j) P s G acc r i.
Proof.
 intros E (cs & fin & C & B). exists ((k,gc,u,Q,t)::cs),fin. split.
 - cbn [chainb childGaps]. now rewrite E.
 - change (acc+(stepIncN (k,gc,u,Q,t)+chainIncN cs fin)=i). now rewrite N.add_assoc.
Qed.
Lemma chain_train j : forall P xm rho D b k u v acc r i,
 InvB P rho D b -> fsRun P rho D b (regGaps j j)=Some (k,u,v) ->
 chainOK 0 (P+j)%nat (sOf xm (LpN (P+j)) u) 6 (acc+3*k) r i ->
 chainOK j P (sOf xm (LpN P) rho) (gC j) acc r i.
Proof.
 induction j as [|j IH];intros P xm rho D b k u v acc r i I E A.
 - injection E as <- <- <-. rewrite Nat.add_0_r,N.mul_0_r,N.add_0_r in A. exact A.
 - cbn [regGaps fsRun Nat.pred] in E. rewrite <-gC_LpN in E.
   destruct (fastStep8 P rho D b _) as [[[k1 rho2] D2]|] eqn:T;[|discriminate].
   destruct (fsRun _ _ _ _ _) as [[[k2 u2] v2]|] eqn:U;[|discriminate].
   injection E as <- <- <-.
   destruct (fastStep8_ok P xm _ _ _ _ (gC j) _ _ _ I T) as [W I2].
   eapply chain_prepend; [exact W|].
   eapply IH; [exact I2|exact U|].
   replace (S P+j)%nat with (P+S j)%nat by lia.
   cbn [stepIncN]. replace (acc+(3*N.of_nat 0+3*k1)+3*k2) with (acc+3*(k1+k2)) by lia. exact A.
Qed.
Definition finish fu fc P s G acc :=
 match finalStep fu fc P s G with
 | Some (fin,r) => Some (r,acc+stepIncN fin)
 | None => None end.
Lemma finish_ok fu fc P s G acc r i :
 finish fu fc P s G acc=Some (r,i) -> chainOK 0 P s G acc r i.
Proof.
 unfold finish. destruct (finalStep _ _ _ _ _) as [[fin t]|] eqn:E;[|discriminate].
 intro A. injection A as <- <-. exists (@nil step),fin. split;[exact (finalStep_ok _ _ _ _ _ _ _ E)|reflexivity].
Qed.
Definition trainJY (j P : nat) (G : N) (f : option fstate) : option (nat * N * N) :=
  match f with
  | Some (LP, xm, rho, Dv, b) =>
    if G =? gC (S j) then if LP =? lin3e0_fastphi.LpF P then if trainChk P (3 * rho - Dv) b (S j) (S j) then
      let '(rho', Dv') := regStateF P rho Dv b (S j) (S j) in
      let LP' := lin3e0_fastphi.LpF (P + S j) in
      Some ((P + S j)%nat, sOf xm LP' rho', gS2C (S j) (S j) + Dv - Dv' - bD b)
    else None else None else None
  | None => None
  end.
Definition sizeOK (j : nat) (f : option fstate) : bool :=
  match f with Some (_, _, rho, Dv, _) => (2 * 4 ^ N.of_nat (S (S j)) <=? 3 * rho - Dv) | None => false end.
Fixpoint chainGY (fu fc tries j : nat) (P : nat) (s G : N) (f : option fstate) (acc : N) {struct j} : option ((nat * N * nat) * N) :=
  match j with
  | O => finish fu fc P s G acc
  | S j' =>
    let try := (Nat.ltb 0 j' && Nat.ltb 0 tries && sizeOK j' f)%bool in
    match (if try then trainJY j' P G f else None) with
    | Some (P', s', inc) => finish fu fc P' s' 6 (acc + inc)
    | None =>
      let t' := if try then Nat.pred tries else tries in
      let H := gC j' in
      match fastOf8 P f G with
      | Some (k1, (LP2, xm, rho2, D2, b2)) => chainGY fu fc t' j' (S P) (sOf xm LP2 rho2) H (Some (LP2, xm, rho2, D2, b2)) (acc + 3 * k1)
      | None =>
        match slowStep fu fc P s G H with
        | Some (st, G') => let '(_, _, _, P2, s2) := st in chainGY fu fc t' j' P2 s2 G' (anaS P2 s2) (acc + stepIncN st)
        | None => None
        end
      end
    end
  end.
Theorem chainGY_sound fu fc j : forall tries P s G f acc r i,
 FInv P s f -> chainGY fu fc tries j P s G f acc=Some (r,i) -> chainOK j P s G acc r i.
Proof.
 induction j as [|j IH];intros tries P s G f acc r i I;[apply finish_ok|].
 cbn [chainGY]. cbv zeta. set (go:=(Nat.ltb 0 j && Nat.ltb 0 tries && sizeOK j f)%bool).
 destruct (if go then trainJY j P G f else None) as [[[Q t] inc]|] eqn:E.
 - destruct go;[|discriminate]. clear IH.
   destruct f as [[[[[LP xm] rho] D] b]|];[|discriminate]. destruct I as [-> [-> I]].
   unfold trainJY in E. destruct (G =? gC (S j)) eqn:HG;[|discriminate].
   destruct (LpN P =? _);[|discriminate]. apply N.eqb_eq in HG. subst G.
   destruct (trainChk _ _ _ _ _) eqn:C;[|discriminate].
   destruct (train_state _ _ _ _ _ _ I C) as (_ & k & u & v & T & A & B).
   rewrite A,lin3e0_fastphi.LpF_eq,<- B in E. injection E as <- <- <-.
   intro R. eapply chain_train; [exact I|exact T|]. eapply finish_ok. exact R.
 - destruct (fastOf8 P f G) as [[k [[[[LP xm] rho] D] b]]|] eqn:F.
   + destruct (fastOf8_ok _ _ _ _ _ _ _ _ _ _ (gC j) I F) as [W J].
     intro T. eapply chain_prepend; [exact W|]. eapply IH; [exact J|exact T].
   + destruct (slowStep fu fc P s G (gC j)) as [[[[[[k gc] u] Q] t] H]|] eqn:S0;[|discriminate].
     intro T. eapply chain_prepend; [eapply slowStep_ok;exact S0|].
     eapply IH; [apply anaS_ok|exact T].
Qed.
Local Close Scope N_scope.
Definition childRunX (tries fs fu fc : nat) (P : nat) (rho gbc : N) : option (nat * N * nat * N * nat) :=
  match genHead fs P rho gbc with
  | Some (k1, gc, kr, P0, s0) =>
    match childChkHead P rho gbc (k1, gc, kr, P0, s0) with
    | Some (G0, c) =>
      match chainGY fu fc tries (S (P - 1)) P0 s0 G0 (anaS P0 s0) 0 with
      | Some ((P', s', uf), i) => Some (P', s', uf, (i + 3 * N.of_nat kr + 3 + 3 * k1)%N, c)
      | None => None
      end
    | None => None
    end
  | None => None
  end.
Lemma childRunX_spec tries fs fu fc P rho gbc r :
  childRunX tries fs fu fc P rho gbc = Some r -> exists ct, childChk P rho gbc ct = Some r.
Proof.
  unfold childRunX.
  destruct (genHead fs P rho gbc) as [[[[[k1 gc] kr] P0] s0]|]; [|discriminate].
  destruct (childChkHead P rho gbc (k1, gc, kr, P0, s0)) as [[G0 c]|] eqn:EH; [|discriminate].
  destruct (chainGY fu fc tries (S (P - 1)) P0 s0 G0 (anaS P0 s0) 0%N) as [[[[P' s'] uf] i]|] eqn:EC;
    [|discriminate].
  intro H. destruct (chainGY_sound _ _ _ _ _ _ _ _ _ _ _ (anaS_ok P0 s0) EC) as (cs & fin & Hcb & Hi).
  rewrite childGaps_eq in Hcb.
  exists (k1, gc, kr, P0, s0, cs, fin). unfold childChk. rewrite EH, Hcb. rewrite <- H.
  unfold incOf. rewrite N.add_0_l in Hi. rewrite Hi. reflexivity.
Qed.

Definition WOvR (Pb : nat) : list run :=
  match goD (dg (lin3e1b_fastphi2.blkW2 Pb (lin3e0_fastphi.LpF Pb - 1)) ++ [0%nat]) [] with (S1, k) :: r => (S1, (k + 7)%N) :: r | r => (S1, 7%N) :: r end.
Lemma WOvR_eq Pb : WOvR Pb = rle_cells (WOvC Pb).
Proof.
  unfold WOvR, WOvC. rewrite <- (app_nil_r (flat (enc _))). change (@nil run) with (rle_cells []). rewrite goD_eq.
  change (@nil run) with (rle_cells []).
  cbn [app rle_cells]. destruct (rle_cells _) as [|[[] k] r]; [reflexivity|reflexivity|]. cbn [pushc sym_eqb]. do 2 f_equal; try lia.
Qed.
Import lin3r_round lin3s14_lmove lin3s11_frame lin3s9_uo lin3c2_coll lin3c2_phi
 lin3d25_comp lin3d25_window lin3d27_death.
(* Check the child in the two exposed gaps.  Both tape suffixes are arbitrary. *)
Definition childY (x : lscfg) : option (lscfg * nat) :=
  let '((c,Z),ZL) := x in
  match mklmv c with
  | Some v =>
    match vdec v, vR v with
    | Some (FE (S P) tE, rho), (S0,gbc) :: R1 =>
      if (tail_eqb (vT v) tE &&
          list_nat_eqb (vDg v) (fst (lin3e1b_fastphi2.phiFNW2 (FE (S P) tE) rho)))%bool then
        match strip (WOvR (S P)) R1 with
        | Some ((S0, Gr) :: Rt) =>
          match childRunX 4 fuS fuU fuC P rho gbc with
          | Some (P',s',uf,inc,cE) =>
            let U := (UoQ P + lin3s6_kd.KdC P + Z.of_nat uf)%Z in
            if (Z.leb 0 U && Z.leb (Z.of_nat cE + U) (Z.of_N Gr))%bool then
              let G := Z.to_N (Z.of_N Gr - Z.of_nat cE - U) in
              Some (((outY (vL0 v) (inc + vn v) (lin3e1b_fastphi2.phiONW2 P' s') t1 (pushm S0 G Rt), Z), ZL), 1%nat)
            else None
          | None => None
          end
        | _ => None
        end
      else None
    | _, _ => None
    end
  | None => None
  end.
Theorem childY_sound x y k : childY x = Some (y,k) -> sdenL x -[tm]->* sdenL y.
Proof.
  destruct x as [[c Z] ZL]. unfold childY.
  destruct (mklmv c) as [v|] eqn:Ev; [|discriminate].
  destruct v as [n L0 Dg T R']. lmred.
  destruct (lin3e0_sim7.decodeW Dg T) as [[[[|P] T'|P T'|P|P] rho]|]; try discriminate.
  destruct T'; try discriminate. destruct R' as [|[[] gbc] R1]; try discriminate.
  destruct (_ && _)%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [ET ED]. apply tail_eqb_eq in ET. subst T. apply list_nat_eqb_eq in ED.
  rewrite lin3e1b_fastphi2.phiFNW2_eq in ED. cbn [phiFN fst] in ED.
  destruct (strip (WOvR (S P)) R1) as [[|[[] Gr] Rt]|] eqn:Er; try discriminate.
  apply strip_spec in Er. subst R1.
  destruct (childRunX _ _ _ _ _ _ _) as [[[[[P' s'] uf] inc] cE]|] eqn:EC; [|discriminate].
  destruct (childRunX_spec _ _ _ _ _ _ _ _ EC) as [ct Hc].
  rewrite UoQ_eq, UoN_eq, lin3s6_kd.KdC_eq, lin3m2_rcfg.KdF_eq. cbv zeta.
  destruct (_ && _)%bool eqn:EU; [|discriminate].
  apply andb_prop in EU as [HU0 HU]. apply Z.leb_le in HU0, HU.
  intro H. apply Some_pair_inj in H as [<- <-].
  set (G2 := (N.to_nat Gr - cE)%nat).
  set (g := Z.to_N (Z.of_N Gr - Z.of_nat cE - (Uout P + Kd P + Z.of_nat uf))).
  pose proof (lin3e16_child.childChk_run P rho gbc ct P' s' uf inc cE (den (L0 ++ matL ZL) 0inf) [] (N.to_nat n)
                G2 (N.to_nat g) (den Rt (den (matI Z) 0inf)) Hc
                ltac:(unfold G2; lia) ltac:(unfold g, G2; lia)) as Run.
  cbn [ls] in Run. apply progress_evstep in Run.
  cbn [sdenL sden]. rewrite outY_eq, <- lm_out_appL, lm_out_app. cbn [appR appL].
  rewrite (readV_frame _ _ _ _ Ev). unfold vX. cbn [vn vL0 vDg vT vR].
  rewrite lm_out_den, ED, lin3s5_child.phiONW2_eq.
  rewrite WOvR_eq, !den_app, pushm_den. cbn [den].
  rewrite den_app, rle_cells_den, WOvC_eq, lin3m3_ovf.WOvN_eq. cbn [den].
  replace (N.to_nat Gr) with (cE + G2)%nat by (unfold G2; lia).
  replace (N.to_nat (inc + n)) with (N.to_nat inc + N.to_nat n)%nat by lia.
  assert (EW : forall X, lin3m2_ahalf.WOv (S P) *> X = D7 (Vpl (S P)) (tc tE *> X)).
  { intro X. unfold D7, lin3m2_ahalf.WOv, Vpl, WP. rewrite rs_flat, Str_app_assoc. reflexivity. }
  rewrite EW. rewrite !den_app in Run. exact Run.
Qed.
End lin3z09_child.

Module lin3z09_eng.
Import lin3b1_jump lin3b2_rle lin3s11_tape lin3s14_ltape lin3s21_fold lin3r_rules lin3t_round
 lin3c6_eng lin3z09_crossy.
(* Place with the word-free budget *)
Local Open Scope N_scope.
Definition placeBY (P : nat) (s G : N) : option N :=
  if s <=? 2 * lin3b1_jump.LpN (S P) then
    let b := bOfY (S P) s in
    if b <=? G then
      let y := (Z.of_N (G - b) - lin3s9_uo.UoQ P - lin3s6_kd.KdC P)%Z in
      if (0 <=? y)%Z then Some (Z.to_N y) else None
    else None
  else None.
Lemma placeBY_eq P s G : placeBY P s G = lin3e12_place.placeB P s G.
Proof.
  unfold placeBY, lin3e12_place.placeB. rewrite bOfY_eq,lin3s9_uo.UoQ_eq.
  cbv zeta. destruct (s <=? _); reflexivity.
Qed.

(* The same placement for both representations. Store a long train as
   one item, and write out the runs of a short train. *)
Definition placed P Y g L0 Rt Z :=
  if (foldMin <=? P - 1)%nat then placeOutT P Y g L0 Rt Z
  else (((C,lin3s3_ret.stackN [2;Y]%N++L0,S1,lin3s17_place.placeRuns P g Rt),Z),[]).
Definition placeMoveY (x : lscfg) : option (lscfg * nat) :=
  match lin3s17_cross.canonArrS x with
  | Some (S P, s, n, G, L0, Rt, Z) =>
    if ((1 <=? P) && (P <=? 70000))%nat then
      match placeBY P s G with
      | Some g => Some (placed P (6 + 3 * s + n) g L0 Rt Z, P)
      | None => None
      end
    else None
  | _ => None
  end.
Lemma placeMoveY_sound x y k : placeMoveY x = Some (y, k) -> sdenL x -[tm]->* sdenL y.
Proof.
  unfold placeMoveY.
  destruct (lin3s17_cross.canonArrS x) as [[[[[[[[|P] s] n] G] L0] Rt] Z]|] eqn:E; try discriminate.
  destruct ((1 <=? P) && (P <=? 70000))%nat eqn:L; [|discriminate].
  rewrite placeBY_eq. destruct (lin3e12_place.placeB P s G) as [g|] eqn:B; [|discriminate].
  intro H. injection H as <- <-. apply andb_prop in L as [L _]. apply Nat.leb_le in L.
  pose proof (lin3s17_place.place_reaches _ _ _ _ _ _ _ _ _ E L B) as Path.
  unfold placed. destruct (foldMin <=? P - 1)%nat; [rewrite placeT_den|]; exact Path.
Qed.
End lin3z09_eng.
