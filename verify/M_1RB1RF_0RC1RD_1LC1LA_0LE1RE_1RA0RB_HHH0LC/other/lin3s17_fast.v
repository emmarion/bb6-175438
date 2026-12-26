From BusyCoq Require BB62 Helper TM.
From L3 Require lin3c1_cfdesc lin3e0_fastphi lin3e1b_fastphi2 lin3s10_core.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3s3_ret lin3s7_blk lin3e9_unit lin3e9_inv lin3e15_psi lin3e15_ucls lin3e15_cross lin3e15_inst lin3s14_ltape lin3s17_cross.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Lemma dig_mod T A B : 0 < A -> 0 < B -> ((T mod (A * (4 * B))) / A) mod 4 = (T / A) mod 4.
Proof.
  intros HA HB. rewrite N.Div0.mod_mul_r. rewrite (N.mul_comm A), N.div_add by lia.
  rewrite (N.div_small (T mod A)) by (apply N.mod_lt; lia). cbn [N.add].
  rewrite N.Div0.mod_mul_r. rewrite (N.mul_comm 4), N.Div0.mod_add. apply N.Div0.mod_mod.
Qed.
Lemma pow4_pos k : 0 < 4 ^ k.
Proof. apply N.neq_0_lt_0, N.pow_nonzero. lia. Qed.
Lemma lowW_mod T k : forall h, (h <= k)%nat -> lowW (T mod 4 ^ N.of_nat (S k)) h = lowW T h.
Proof.
  induction h as [|h IH]; intro Hk; [reflexivity|]. cbn [lowW]. rewrite IH by lia. f_equal. f_equal.
  replace (N.of_nat (S k)) with (N.of_nat (S h) + (1 + N.of_nat (k - S h))) by lia.
  rewrite N.pow_add_r, N.pow_add_r, N.pow_1_r.
  apply dig_mod; apply pow4_pos.
Qed.
Fixpoint lowF (d : nat) (T : N) (h : nat) : list ps :=
  match d with
  | O => lowW T h
  | S d' => if (h <=? 24)%nat then lowW T h else
            let h2 := Nat.div2 h in
            lowF d' (T / 4 ^ N.of_nat h2) (h - h2) ++ lowF d' (T mod 4 ^ N.of_nat (S h2)) h2
  end.
Lemma div2_le h : (Nat.div2 h <= h)%nat.
Proof. pose proof (Nat.div2_odd h) as E. destruct (Nat.odd h); cbn in E; lia. Qed.
Lemma lowF_eq d : forall T h, lowF d T h = lowW T h.
Proof.
  induction d as [|d IH]; intros T h; [reflexivity|]. cbn [lowF].
  destruct (h <=? 24)%nat; [reflexivity|]. cbv zeta. rewrite !IH.
  rewrite (lowW_mod T (Nat.div2 h) (Nat.div2 h)) by lia.
  rewrite <- lowW_app. f_equal. pose proof (div2_le h). lia.
Qed.
Definition DD : N := 1099511627776.
Definition CC : N := 1099511627777.
Definition okc1 (x : ps) (r : option (N * N)) : option (N * N) :=
  match r with
  | None => None
  | Some (l, s) =>
    let l' := N.min (4 * l + 1) CC in
    match x with
    | pDp => if s =? 0 then Some (l', 4 * l) else None
    | pBp => if s =? 0 then Some (l', 2 * l - 1) else None
    | lin3k_phi.pA => if ((DD <? s) || ((1 <=? s) && (s <? DD)))%bool then Some (l', s - 1) else None
    | pD => Some (l', s + 3 * l)
    | pC => Some (l', s + 2 * l)
    | pB => Some (l', s + l - 1)
    end
  end.
Fixpoint okGc (w : list ps) : option (N * N) := match w with [] => Some (1, 0) | x :: v => okc1 x (okGc v) end.
Lemma min_step l : N.min (4 * N.min l CC + 1) CC = N.min (4 * l + 1) CC.
Proof.
  unfold CC. destruct (N.min_spec l 1099511627777) as [[? ->]|[? ->]].
  - reflexivity.
  - rewrite !N.min_r by lia. reflexivity.
Qed.
Lemma some2 {A B : Type} (a a' : A) (b b' : B) : Some (a, b) = Some (a', b') -> a = a' /\ b = b'.
Proof. intro H. injection H as -> ->. split; reflexivity. Qed.
Lemma okGc_sound w : forall lc sb, okGc w = Some (lc, sb) ->
  exists l sl, okGS w = Some (l, sl) /\ lc = N.min l CC /\ sb <= sl /\ (sb < DD -> sl = sb) /\ 1 <= l.
Proof.
  induction w as [|x v IH]; intros lc sb H.
  - cbn in H. injection H as <- <-. exists 1, 0. repeat split; try reflexivity; unfold DD; lia.
  - cbn [okGc] in H. destruct (okGc v) as [[l0 s0]|]; [|discriminate].
    destruct (IH l0 s0 eq_refl) as (l & sl & E & El & Hle & Hex & Hl1). clear IH.
    cbn [okGS]. rewrite E. unfold okc1 in H. cbv zeta in H.
    assert (Hm : (l0 = l /\ l <= CC) \/ (l0 = CC /\ CC <= l)).
    { rewrite El. destruct (N.min_spec l CC) as [[? ->]|[? ->]]; lia. }
    unfold DD in *. assert (ECC : CC = 1099511627777) by reflexivity.
    destruct x; cbn [okG1].
    + destruct ((1099511627776 <? s0) || ((1 <=? s0) && (s0 <? 1099511627776)))%bool eqn:Eb; [|discriminate].
      apply some2 in H as [<- <-].
      assert (H1 : 1 <= s0 /\ s0 <> 1099511627776).
      { apply orb_prop in Eb as [Eb|Eb]; [apply N.ltb_lt in Eb; lia|].
        apply andb_prop in Eb as [E1 E2]. apply N.leb_le in E1. apply N.ltb_lt in E2. lia. }
      destruct (N.leb_spec 1 sl); [|lia].
      eexists _, _. split; [reflexivity|]. split; [rewrite El; apply min_step|]. repeat split; lia.
    + apply some2 in H as [<- <-]. eexists _, _. split; [reflexivity|]. split; [rewrite El; apply min_step|]. repeat split; lia.
    + destruct (N.eqb_spec s0 0); [|discriminate]. apply some2 in H as [<- <-].
      destruct (N.eqb_spec sl 0); [|lia].
      eexists _, _. split; [reflexivity|]. split; [rewrite El; apply min_step|].
      repeat split; lia.
    + apply some2 in H as [<- <-]. eexists _, _. split; [reflexivity|]. split; [rewrite El; apply min_step|]. repeat split; lia.
    + apply some2 in H as [<- <-]. eexists _, _. split; [reflexivity|]. split; [rewrite El; apply min_step|]. repeat split; lia.
    + destruct (N.eqb_spec s0 0); [|discriminate]. apply some2 in H as [<- <-].
      destruct (N.eqb_spec sl 0); [|lia].
      eexists _, _. split; [reflexivity|]. split; [rewrite El; apply min_step|]. repeat split; lia.
Qed.
Lemma okGc_isS w : isS (okGc w) = true -> isS (okGS w) = true.
Proof.
  destruct (okGc w) as [[lc sb]|] eqn:E; [|discriminate]. intros _.
  destruct (okGc_sound _ _ _ E) as (l & sl & -> & _). reflexivity.
Qed.
Definition landWf (d : nat) (A : Z) (c : ucl) (P : nat) (r : N) : option (list ps * bool) :=
  let Y := (A - 4 * Z.of_N (r / 4) + uD c)%Z in let Yn := Z.to_N Y in
  if (r mod 4 =? ub c) && (RloG c P <=? r) && (0 <=? Y)%Z && (Yn mod 4 =? 0) && (Yn <? 2 * 4 ^ N.of_nat (S P)) then
    let w := lowF d Yn P in
    let k := (P - length (uvi c))%nat in let u := firstn k w in
    if pseq (skipn k w) (map unfz (uvi c)) && isS (okGc (u ++ uvi c)) && isS (okGc (u ++ uvo c))
    then Some (u, 4 ^ N.of_nat (S P) <=? Yn) else None
  else None.
Lemma landWf_imp d A c P r x : landWf d A c P r = Some x -> landW A c P r = Some x.
Proof.
  unfold landWf, landW. cbv zeta. rewrite lowF_eq.
  set (Y := (A - 4 * Z.of_N (r / 4) + uD c)%Z). set (Yn := Z.to_N Y). set (w := lowW Yn P).
  set (k := (P - length (uvi c))%nat).
  destruct ((r mod 4 =? ub c) && (RloG c P <=? r) && (0 <=? Y)%Z && (Yn mod 4 =? 0) && (Yn <? 2 * 4 ^ N.of_nat (S P)))
    eqn:E1; [|discriminate].
  destruct (pseq (skipn k w) (map unfz (uvi c)) && isS (okGc (firstn k w ++ uvi c)) && isS (okGc (firstn k w ++ uvo c)))
    eqn:E2; [|discriminate].
  apply andb_prop in E2 as [E2 E5]. apply andb_prop in E2 as [E3 E4].
  rewrite E3, (okGc_isS _ E4), (okGc_isS _ E5). cbn [andb]. intro H. exact H.
Qed.
Fixpoint firstLandf (d : nat) (A : Z) (cs : list ucl) (P : nat) (r : N) : option (ucl * list ps * bool) :=
  match cs with
  | [] => None
  | c :: cs' => match landWf d A c P r with Some (u, hb) => Some (c, u, hb) | None => firstLandf d A cs' P r end
  end.
Lemma firstLandf_ok d P r : forall cs c u hb, firstLandf d (AP P) cs P r = Some (c, u, hb) -> In c cs /\ LandW c P r u hb.
Proof.
  induction cs as [|c0 cs IH]; intros c u hb H; cbn [firstLandf] in H; [discriminate|].
  destruct (landWf d (AP P) c0 P r) as [[u0 hb0]|] eqn:E.
  - injection H as <- <- <-. split; [left; reflexivity|exact (landW_ok _ _ _ _ _ (landWf_imp _ _ _ _ _ _ E))].
  - destruct (IH _ _ _ H) as [H1 H2]. split; [right; exact H1|exact H2].
Qed.
Definition idxF (E : Z) (cu cv : N) (len : nat) : N := Z.to_N (E + Z.of_N (cu + cv) + 2 * Z.of_nat len) / 3.
Lemma idxF_ok w E cu cv : okG w -> Ev w = E -> cellsW w = cu + cv -> idx w = idxF E cu cv (length w).
Proof.
  intros Hok HE Hc. destruct (okG_blk w Hok) as (Hf & _).
  pose proof (idx3 w Hf) as H3. rewrite HE, Hc in H3. unfold idxF. rewrite <- H3.
  replace (Z.to_N (3 * Z.of_N (idx w))) with (idx w * 3) by lia.
  rewrite N.div_mul by lia. reflexivity.
Qed.
Definition YhOf (A : Z) (P : nat) (r : N) (hb : bool) : Z :=
  (A - 4 * Z.of_N (r / 4) - (if hb then 4 ^ Z.of_nat (S P) else 0))%Z.
Definition exSf (c : ucl) (P : nat) (Yh : Z) (cu : N) (hb : bool) : N :=
  stOf (S P) hb (idxF (4 * Yh + uAl c) cu (cellsW (uvo c)) (S P)).
Definition exNf (c : ucl) (P : nat) (Yh : Z) (cu : N) (hb : bool) : N :=
  3 * (scN P - stOf P hb (idxF Yh cu (cellsW (uvi c)) P)) + 2 + udc c.
Lemma exit_fast c P r u hb : uOK c = true -> LandW c P r u hb ->
  exSG c P u hb = exSf c P (YhOf (AP P) P r hb) (cellsW u) hb /\
  exNG c P u hb = exNf c P (YhOf (AP P) P r hb) (cellsW u) hb.
Proof.
  intros Hok (Hm4 & Hlo & Hnu & Hlen & Hk1 & Hk2 & HY).
  unfold uOK in Hok.
  apply andb_prop in Hok as [Hk0 _]. apply andb_prop in Hk0 as [Hk0 _]. apply andb_prop in Hk0 as [Hk0 _].
  apply andb_prop in Hk0 as [Hk0 _]. apply andb_prop in Hk0 as [_ Hl2]. apply Nat.eqb_eq in Hl2.
  assert (EY : Ev (u ++ uvi c) = YhOf (AP P) P r hb).
  { unfold YhOf. unfold Y1 in HY. destruct hb; lia. }
  assert (Elo : length (u ++ uvo c) = S P) by (rewrite length_app in *; lia).
  assert (EV : Ev (u ++ uvo c) = (4 * YhOf (AP P) P r hb + uAl c)%Z).
  { rewrite <- EY. rewrite !(Ev_app u _ Hnu). unfold uAl. rewrite Hl2, Nat2Z.inj_succ, Z.pow_succ_r by lia. lia. }
  unfold exSG, exNG, slG, exSf, exNf.
  rewrite (idxF_ok (u ++ uvo c) _ (cellsW u) (cellsW (uvo c)) Hk2 EV (cellsW_app' _ _)), Elo.
  rewrite (idxF_ok (u ++ uvi c) _ (cellsW u) (cellsW (uvi c)) Hk1 EY (cellsW_app' _ _)), Hlen.
  split; reflexivity.
Qed.
Fixpoint crossRf (cs : list ucl) (d : nat) (A K : Z) (P : nat) (R L : list run) (s n G r : N) {struct R} : crossRes :=
  match R with
  | (S1, m) :: (S0, G2) :: R' =>
    if (m =? 6) && (4096 <=? G2) then
      match firstLandf d A cs P r with
      | Some (c, u, hb) =>
        let Yh := YhOf A P r hb in let cu := cellsW u in
        let s1 := exSf c P Yh cu hb in let n1 := exNf c P Yh cu hb in
        let L1 := stackN [2; 6 + 3 * s + n] ++ L in
        let rn := (Z.of_N G2 - 4 + 4 * Z.of_N r - K)%Z in
        if (0 <=? rn)%Z then
          let '(k, L', s', n', G', R'') := crossRf cs d A K P R' L1 s1 n1 (G2 - ue c) (Z.to_N rn) in
          (S k, L', s', n', G', R'')
        else (1%nat, L1, s1, n1, G2 - ue c, R')
      | None => (O, L, s, n, G, R)
      end
    else (O, L, s, n, G, R)
  | _ => (O, L, s, n, G, R)
  end.
Theorem crossRf_sound cs d P : clsOK cs -> (1 <= P)%nat -> forall R L s n G r k L' s' n' G' R'',
  s <= 2 * LpN (S P) -> (Z.of_N G - Z.of_N (bOf (S P) s) = Z.of_N r)%Z ->
  crossRf cs d (AP P) (KR P) P R L s n G r = (k, L', s', n', G', R'') ->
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
  cbn [crossRf].
  destruct ((m =? 6) && (4096 <=? G2)) eqn:Eb; [|apply Stop; exact Hs].
  apply andb_prop in Eb as [Em HG2]. apply N.eqb_eq in Em. subst m. apply N.leb_le in HG2.
  destruct (firstLandf d (AP P) cs P r) as [[[c u] hb]|] eqn:EL; [|apply Stop; exact Hs].
  destruct (firstLandf_ok _ _ _ _ _ _ _ EL) as [Hin HL].
  destruct (Hcs c Hin) as (Hok & Hue & Hrun).
  assert (Hb : bOf (S P) s <= G) by lia.
  assert (Er : G - bOf (S P) s = r) by lia.
  rewrite <- Er in HL.
  assert (U := fun l0 rr => eG_unit_w c Hok Hrun P HP s n G G2 l0 rr u hb Hs Hb HL HG2).
  cbv zeta in U. rewrite Er in U, HL.
  destruct (exit_fast c P r u hb Hok HL) as [ES EN]. rewrite ES, EN in U.
  cbv zeta.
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
  - destruct (crossRf cs d (AP P) (KR P) P R' (stackN [2; 6 + 3 * s + n] ++ L) s1 n1 (G2 - ue c)
               (Z.to_N (Z.of_N G2 - 4 + 4 * Z.of_N r - KR P))) as [[[[[k1 L1] s2] n2] G1] R1] eqn:ER.
    intro E. injection E as <- <- <- <- <- <-.
    assert (Hinv : (Z.of_N (G2 - ue c) - Z.of_N (bOf (S P) s1) = Z.of_N (Z.to_N (Z.of_N G2 - 4 + 4 * Z.of_N r - KR P)))%Z) by lia.
    destruct (IH R' _ _ _ _ _ _ _ _ _ _ _ Hs1 Hinv ER) as (Hs' & Run2).
    split; [exact Hs'|]. intros zl zr. eapply evstep_trans; [apply Run1|apply Run2].
  - intro E. injection E as <- <- <- <- <- <-. split; [exact Hs1|]. exact Run1.
Qed.
Definition kapF (P : nat) : N := cellsW (lin3e1b_fastphi2.blkW2 P (LpN P - 3)).
Lemma kapF_eq P : kapF P = kap P.
Proof. unfold kapF, kap. rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_eq. reflexivity. Qed.
Definition APf (P : nat) : Z := (6 * Z.of_N (LpN P) - 8 - 2 * Z.of_nat P - Z.of_N (kapF P))%Z.
Lemma APf_eq P : (1 <= P)%nat -> APf P = AP P.
Proof. intro HP. unfold APf. rewrite kapF_eq, (AP_closed P HP). reflexivity. Qed.
Definition KUf (P : nat) : Z := (24 * Z.of_N (LpN P) - 6 * Z.of_nat P + 2 - 3 * Z.of_N (kapF P))%Z.
Lemma KUf_eq P : (1 <= P)%nat -> KUf P = KR P.
Proof. intro HP. unfold KUf. rewrite kapF_eq. exact (proj2 (KUc_ok P HP)). Qed.
Definition bOfF (q : nat) (s : N) : N :=
  lin3s10_core.usedFNC (FO q t1) s s + N.of_nat (lin3c1_cfdesc.usedEndF4 q t1) + N.of_nat (cQ q).
Lemma bOfF_eq q s : bOfF q s = bOf q s.
Proof. unfold bOfF, bOf. rewrite lin3s10_core.usedFNC_eq, lin3c1_cfdesc.usedEndF4_eq. reflexivity. Qed.
Definition hasMarker (R : list run) : bool :=
  match R with (S1, m) :: (S0, G2) :: _ => (m =? 6) && (4096 <=? G2) | _ => false end.
Definition crossMoveF (x : lscfg) : option (lscfg * nat) :=
  match canonArrS x with
  | Some (S P, s, n, G, L0, Rt, Z) =>
    if ((1 <=? P)%nat && hasMarker Rt && (s <=? 2 * LpN (S P)))%bool then
      let b := bOfF (S P) s in
      if b <=? G then
        let '(k, L', s', n', G', R'') := crossRf allcls 20 (APf P) (KUf P) P Rt L0 s n G (G - b) in
        match k with O => None | S _ => Some (outCfg P L' s' n' G' R'' Z, k) end
      else None
    else None
  | _ => None
  end.
Theorem crossMoveF_sound x y k : crossMoveF x = Some (y, k) -> sdenL x -[tm]->* sdenL y.
Proof.
  unfold crossMoveF. destruct (canonArrS x) as [[[[[[[q s] n] G] L0] Rt] Z]|] eqn:EA; [|discriminate].
  destruct q as [|P]; [discriminate|].
  destruct ((1 <=? P)%nat && hasMarker Rt && (s <=? 2 * LpN (S P)))%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [Eb Hs]. apply andb_prop in Eb as [HP _].
  apply Nat.leb_le in HP. apply N.leb_le in Hs. cbv zeta.
  rewrite bOfF_eq, (APf_eq P HP), (KUf_eq P HP).
  destruct (N.leb_spec (bOf (S P) s) G) as [Hb|]; [|discriminate].
  destruct (crossRf allcls 20 (AP P) (KR P) P Rt L0 s n G (G - bOf (S P) s)) as [[[[[k1 L1] s1] n1] G1] R1] eqn:ER.
  destruct k1 as [|k1]; [discriminate|]. intro H. injection H as <- <-.
  assert (Hinv : (Z.of_N G - Z.of_N (bOf (S P) s) = Z.of_N (G - bOf (S P) s))%Z) by lia.
  destruct (crossRf_sound allcls 20 P allcls_ok HP _ _ _ _ _ _ _ _ _ _ _ _ Hs Hinv ER) as (_ & Run).
  rewrite (canonArrS_den _ _ _ _ _ _ _ _ EA), outCfg_den. apply Run.
Qed.
