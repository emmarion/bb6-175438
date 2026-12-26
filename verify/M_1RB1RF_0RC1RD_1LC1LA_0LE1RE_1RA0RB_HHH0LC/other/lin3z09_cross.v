From Coq Require Import Lia. Unset Lia Cache. Unset Nia Cache.
(* lin3z09: text and proofs of lin3z04_cross.v over the word map lin3z09_blk.blkY (constant work per letter); same theorems.
   For L3 = 1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_rules lin3t_round lin3k_phi lin3b1_jump.
From L3 Require Import lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim lin3e0_sim7 lin3s4_sim lin3r2_halt lin3r6_sym.
From L3 Require Import lin3r8_sym lin3r8_abs lin3r8_cont lin3r8_tab lin3s3_ret lin3s3_fdesc.
From L3 Require Import lin3r15_cont lin3r16_win lin3r19_jump lin3r20_round lin3r20_jumpc lin3r20_mtab lin3s7_blk lin3s7_cells lin3r13_psi lin3e8_arith lin3e9_unit lin3e9_inv lin3e15_psi lin3e15_ucls lin3e15_cross lin3e15_inst.
From L3 Require Import lin3s10_lm lin3s11_tape lin3s11_frame lin3s14_ltape lin3e11_left lin3s17_cross lin3s17_fast lin3c7_cross.
From L3 Require lin3e1b_fastphi2 lin3e0_fastphi lin3s10_core lin3c1_cfdesc lin3s11_train.
From L3 Require Import lin3z09_blk.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Set Warnings "-abstract-large-number".
Local Open Scope N_scope.

Definition okF1 (M : N) (x : ps) (r : option (N * N)) : option (N * N) :=
  match r with
  | None => None
  | Some (l, s) =>
    let l' := if M <=? l then l else 4 * l + 1 in
    match x with
    | pDp => if s =? 0 then Some (l', 4 * l) else None
    | pBp => if s =? 0 then Some (l', 2 * l - 1) else None
    | lin3k_phi.pA => if 1 <=? s then Some (l', s - 1) else None
    | pD => Some (l', if M <=? s then s else s + 3 * l)
    | pC => Some (l', if M <=? s then s else s + 2 * l)
    | pB => Some (l', if M <=? s then s else s + l - 1)
    end
  end.
Fixpoint okF (M : N) (w : list ps) : option (N * N) := match w with [] => Some (1, 0) | x :: v => okF1 M x (okF M v) end.

(* the saturated pair (lf, sf) against the exact one (l, sl) after k pairs *)
Definition satR (M k l sl lf sf : N) : Prop :=
  1 <= lf /\ sl < l /\ (lf = l \/ (M <= lf /\ lf <= l)) /\ (sf = sl \/ (sf <= sl /\ M <= sf + k)).
Lemma okF_ok M w : N.of_nat (length w) + 2 <= M ->
  match okGS w, okF M w with
  | Some (l, sl), Some (lf, sf) => satR M (N.of_nat (length w)) l sl lf sf
  | None, None => True
  | _, _ => False
  end.
Proof.
  induction w as [|x v IH]; intro HM; [cbn; unfold satR; lia|].
  cbn [length] in HM. specialize (IH ltac:(lia)). cbn [okGS okF length].
  destruct (okGS v) as [[l sl]|], (okF M v) as [[lf sf]|]; try contradiction; [|exact I].
  destruct IH as (H1 & H2 & H3 & H4).
  destruct x; cbn [okG1 okF1]; repeat match goal with
    | |- context [N.eqb ?a ?b] => destruct (N.eqb_spec a b); try lia
    | |- context [N.leb ?a ?b] => destruct (N.leb_spec a b); try lia
    end; try exact I; unfold satR; lia.
Qed.

Definition okSF (w : list ps) : bool := match okF (N.of_nat (length w) + 2) w with Some _ => true | None => false end.
Theorem okSF_eq w : okSF w = isS (okGS w).
Proof.
  unfold okSF, isS. pose proof (okF_ok (N.of_nat (length w) + 2) w ltac:(lia)) as H.
  destruct (okGS w) as [[l sl]|], (okF _ w) as [[lf sf]|]; try contradiction; reflexivity.
Qed.

Definition landZ (A : Z) (c : ucl) (P : nat) (r : N) : option (list ps * bool) :=
  if r mod 4 =? ub c then if RloG c P <=? r then
  let Y := (A - 4 * Z.of_N (r / 4) + uD c)%Z in
  if (0 <=? Y)%Z then
  let Yn := Z.to_N Y in
  if Yn mod 4 =? 0 then if Yn <? 2 * 4 ^ N.of_nat (S P) then
    let w := lowWL Yn P in
    let k := (P - length (uvi c))%nat in
    if pseq (skipn k w) (map unfz (uvi c)) then
      let u := firstn k w in
      if okSF (u ++ uvi c) then if okSF (u ++ uvo c) then Some (u, 4 ^ N.of_nat (S P) <=? Yn) else None else None
    else None
  else None else None else None else None else None.
Lemma landZ_imp A c P r x : landZ A c P r = Some x -> landW A c P r = Some x.
Proof.
  unfold landZ, landW. cbv zeta. rewrite lowWL_eq, !okSF_eq.
  repeat match goal with |- (if ?b then _ else None) = Some _ -> _ => destruct b; [|discriminate] end.
  cbn [andb]. exact (fun H => H).
Qed.
Fixpoint firstLandZ (A : Z) (cs : list ucl) (P : nat) (r : N) : option (ucl * list ps * bool) :=
  match cs with
  | [] => None
  | c :: cs' => match landZ A c P r with Some (u, hb) => Some (c, u, hb) | None => firstLandZ A cs' P r end
  end.
Lemma firstLandZ_ok P r : forall cs c u hb, firstLandZ (AP P) cs P r = Some (c, u, hb) -> In c cs /\ LandW c P r u hb.
Proof.
  induction cs as [|c0 cs IH]; intros c u hb H; cbn [firstLandZ] in H; [discriminate|].
  destruct (landZ (AP P) c0 P r) as [[u0 hb0]|] eqn:E.
  - injection H as <- <- <-. split; [left; reflexivity|exact (landW_ok _ _ _ _ _ (landZ_imp _ _ _ _ _ E))].
  - destruct (IH _ _ _ H) as [H1 H2]. split; [right; exact H1|exact H2].
Qed.

Fixpoint crossRZ (cs : list ucl) (A K : Z) (P : nat) (R L : list run) (s n G r : N) {struct R} : crossRes :=
  match R with
  | (S1, m) :: (S0, G2) :: R' =>
    if (m =? 6) && (4096 <=? G2) then
      match firstLandZ A cs P r with
      | Some (c, u, hb) =>
        let Yh := YhOf A P r hb in let cu := cellsW u in
        let s1 := exSf c P Yh cu hb in let n1 := exNf c P Yh cu hb in
        let L1 := stackN [2; 6 + 3 * s + n] ++ L in
        let rn := (Z.of_N G2 - 4 + 4 * Z.of_N r - K)%Z in
        if (0 <=? rn)%Z then
          let '(k, L', s', n', G', R'') := crossRZ cs A K P R' L1 s1 n1 (G2 - ue c) (Z.to_N rn) in
          (S k, L', s', n', G', R'')
        else (1%nat, L1, s1, n1, G2 - ue c, R')
      | None => (O, L, s, n, G, R)
      end
    else (O, L, s, n, G, R)
  | _ => (O, L, s, n, G, R)
  end.

Theorem crossRZ_sound cs P : clsOK cs -> (1 <= P)%nat -> forall R L s n G r k L' s' n' G' R'',
  s <= 2 * LpN (S P) -> (Z.of_N G - Z.of_N (bOf (S P) s) = Z.of_N r)%Z ->
  crossRZ cs (AP P) (KR P) P R L s n G r = (k, L', s', n', G', R'') ->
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
  cbn [crossRZ].
  destruct ((m =? 6) && (4096 <=? G2)) eqn:Eb; [|apply Stop; exact Hs].
  apply andb_prop in Eb as [Em HG2]. apply N.eqb_eq in Em. subst m. apply N.leb_le in HG2.
  destruct (firstLandZ (AP P) cs P r) as [[[c u] hb]|] eqn:EL; [|apply Stop; exact Hs].
  destruct (firstLandZ_ok _ _ _ _ _ _ EL) as [Hin HL].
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
  - destruct (crossRZ cs (AP P) (KR P) P R' (stackN [2; 6 + 3 * s + n] ++ L) s1 n1 (G2 - ue c)
               (Z.to_N (Z.of_N G2 - 4 + 4 * Z.of_N r - KR P))) as [[[[[k1 L1] s2] n2] G1] R1] eqn:ER.
    intro E. injection E as <- <- <- <- <- <-.
    assert (Hinv : (Z.of_N (G2 - ue c) - Z.of_N (bOf (S P) s1) = Z.of_N (Z.to_N (Z.of_N G2 - 4 + 4 * Z.of_N r - KR P)))%Z) by lia.
    destruct (IH R' _ _ _ _ _ _ _ _ _ _ _ Hs1 Hinv ER) as (Hs' & Run2).
    split; [exact Hs'|]. intros zl zr. eapply evstep_trans; [apply Run1|apply Run2].
  - intro E. injection E as <- <- <- <- <- <-. split; [exact Hs1|]. exact Run1.
Qed.


Definition kapZ (P : nat) : N := cellsW (blkY P (lin3e0_fastphi.LpF P - 3)).
Lemma kapZ_eq P : kapZ P = kapF P.
Proof. unfold kapZ, kapF. rewrite blkY_W2, lin3e0_fastphi.LpF_eq. reflexivity. Qed.
Definition APz (P : nat) : Z := (6 * Z.of_N (lin3e0_fastphi.LpF P) - 8 - 2 * Z.of_nat P - Z.of_N (kapZ P))%Z.
Definition KUz (P : nat) : Z := (24 * Z.of_N (lin3e0_fastphi.LpF P) - 6 * Z.of_nat P + 2 - 3 * Z.of_N (kapZ P))%Z.
Lemma APz_eq P : (1 <= P)%nat -> APz P = AP P.
Proof. intro HP. rewrite <- (APf_eq P HP). unfold APz, APf. rewrite kapZ_eq, lin3e0_fastphi.LpF_eq. reflexivity. Qed.
Lemma KUz_eq P : (1 <= P)%nat -> KUz P = KR P.
Proof. intro HP. rewrite <- (KUf_eq P HP). unfold KUz, KUf. rewrite kapZ_eq, lin3e0_fastphi.LpF_eq. reflexivity. Qed.

Definition crossMoveZ (x : lscfg) : option (lscfg * nat) :=
  match canonArrS x with
  | Some (S P, s, n, G, L0, Rt, Z) =>
    if ((1 <=? P)%nat && hasMarker Rt && (s <=? 2 * LpN (S P)))%bool then
      let b := bOfF (S P) s in
      if b <=? G then
        let '(k, L', s', n', G', R'') := crossRZ allcls (APz P) (KUz P) P Rt L0 s n G (G - b) in
        match k with O => None | S _ => Some (outCfg P L' s' n' G' R'' Z, k) end
      else None
    else None
  | _ => None
  end.

Theorem crossMoveZ_sound x y k : crossMoveZ x = Some (y, k) -> sdenL x -[tm]->* sdenL y.
Proof.
  unfold crossMoveZ. destruct (canonArrS x) as [[[[[[[q s] n] G] L0] Rt] Z]|] eqn:EA; [|discriminate].
  destruct q as [|P]; [discriminate|].
  destruct ((1 <=? P)%nat && hasMarker Rt && (s <=? 2 * LpN (S P)))%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [Eb Hs]. apply andb_prop in Eb as [HP _].
  apply Nat.leb_le in HP. apply N.leb_le in Hs. cbv zeta.
  rewrite bOfF_eq, (APz_eq P HP), (KUz_eq P HP).
  destruct (N.leb_spec (bOf (S P) s) G) as [Hb|]; [|discriminate].
  destruct (crossRZ allcls (AP P) (KR P) P Rt L0 s n G (G - bOf (S P) s)) as [[[[[k1 L1] s1] n1] G1] R1] eqn:ER.
  destruct k1 as [|k1]; [discriminate|]. intro H. injection H as <- <-.
  assert (Hinv : (Z.of_N G - Z.of_N (bOf (S P) s) = Z.of_N (G - bOf (S P) s))%Z) by lia.
  destruct (crossRZ_sound allcls P allcls_ok HP _ _ _ _ _ _ _ _ _ _ _ _ Hs Hinv ER) as (_ & Run).
  rewrite (canonArrS_den _ _ _ _ _ _ _ _ EA), outCfg_den. apply Run.
Qed.
