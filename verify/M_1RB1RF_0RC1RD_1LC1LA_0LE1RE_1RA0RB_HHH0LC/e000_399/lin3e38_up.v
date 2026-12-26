From L3 Require lin3d25_window lin3e0_fastphi lin3m2_ahalf lin3s3_fdesc lin3s6_kd.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3e8_arith lin3e9_unit lin3e9_inv lin3e16_child lin3e19_cert lin3e20_zone lin3e27_geo lin3e27_merge lin3e27_law lin3e28_cert lin3e30_carry lin3e34_tr.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition rsOf (s : lst) : list Z := fst (fst (fst s)).
Section UpL.
Variables (P h : nat) (c lam kap lo M : Z) (ent : bool) (k0 : nat) (D0 : Z).
Hypothesis HKc : LvK P h c lam kap lo M ent k0 D0.
Variables (K UKv A OG PEt psiE0 cOvv MR B0 PE8 m5 CDv FFc Pcz psiO0 uEcQ ccU : Z) (L6 : N) (PEn : nat).
Hypothesis EK : K = KR P.
Hypothesis EUK : UKv = lin3d25_window.UoN P + lin3s6_kd.KdC P.
Hypothesis EA : A = 128 * 4 ^ Z.of_nat P.
Hypothesis EOG : OG = OGc (S P) (KR P) true.
Hypothesis EPEt : PEt = PEc (S P) (KR P) true.
Hypothesis EpsiE : psiE0 = psi (FE (2 * S P + 2) tE) 0.
Hypothesis EcOv : cOvv = Z.of_nat (lin3m2_ahalf.cOv (2 * S P + 2)).
Hypothesis EMR : MR = MRof P M.
Hypothesis EB0 : B0 = B0of P M.
Hypothesis EL6 : L6 = (6 * lin3e0_fastphi.LpF P)%N.
Hypothesis EPEn : PEn = (2 * S P + 2)%nat.
Hypothesis EPE8 : PE8 = 4 * Z.of_nat (2 * S P + 2) + 8.
Hypothesis Em5 : m5 = 5 * 4 ^ Z.of_nat (2 * S P + 2).
Hypothesis ECD : CDv = CD P.
Hypothesis EFF : FFc = FF (2 * P + 3).
Hypothesis EPcz : Pcz = Z.of_nat (2 * P + 3).
Hypothesis EpsiO : psiO0 = psi (FO (2 * (2 * P + 3) + 3) tE) 0.
Hypothesis EuE : uEcQ = Z.of_nat (lin3s3_fdesc.usedEndF (2 * (2 * P + 3) + 3) t1) + Z.of_nat (cQ (2 * (2 * P + 3) + 3)).
Hypothesis EccU : ccU = Z.of_nat (debc (2 * P + 3)) + U16' P.
Hypothesis Hdeb : debB (2 * P + 3) = true.
Hypothesis HU16 : 0 <= U16' P.
Variable up : Z -> Z -> list lev -> option (N * list lev).
Hypothesis up_ok : forall X r z Y1 z', up X r z = Some (Y1, z') -> AscV (Pnx P) X r z Y1 z'.
Variables kc0 jc kk : nat.
Definition capSb (r : Z) (rs : list Z) : bool :=
  muL lam ^ Z.of_nat (length rs) * vL lam kap r <=? lam ^ Z.of_nat (length rs) * vL lam kap M.
Lemma capSb_ok r rs : capSb r rs = true -> capS lam kap M r rs.
Proof. unfold capSb, capS. apply Z.leb_le. Qed.
Definition newLv (r : Z) (rs : list Z) : list Z := trR K r (map (gOut K) rs).
Lemma newLv_eq r rs : newLv r rs = newL P r rs.
Proof. unfold newLv, newL. rewrite EK. reflexivity. Qed.
Definition upL (X r : Z) (lv : option lst) (z3 : list lev) : option (N * lst * list lev) :=
  match lv with
  | None =>
    match z3 with
    | [] => if ((0 <=? r) && (Z.max 4100 (MR + 4) <=? r - UKv))%bool
            then Some (Z.to_N X, ([], L6, Some (Z.to_N (r - UKv)), None), []) else None
    | _ => None
    end
  | Some (rs, Gx, None, ob) =>
    let l := newLv r rs in
    if capSb r rs then Some (Z.to_N X, (l, L6, Some (Z.to_N (gz Gx + 4 * last l 0 - K - UKv)), ob), z3) else None
  | Some (rs, Gx, Some g, None) =>
    let l := newLv r rs in
    let rl := last l 0 in
    if capSb r rs
    then Some (Z.to_N X, (removelast l, Z.to_N ((A + 1) * rl + OG), None,
                          Some (Z.to_N (Z.of_N g - 4 - (A * rl + PEt - psiE0) - cOvv))), z3)
    else None
  | Some (rs, Gx, Some g, Some gf) =>
    let l := newLv r rs in
    let rl := last l 0 in
    let psiEd := A * rl + PEt in
    let g4 := Z.of_N g - 4 in
    let Yz := psiEd - g4 + PE8 in
    let y := Z.of_N gf - ccU in
    let Psi15 := CDv - 30 * FFc * (psiEd - g4) in
    let EX := Psi15 + 15 * ((A + 1) * rl + OG - 3 - psiEd + g4) + 5 * (2 * FFc + 12 * Pcz + 55) in
    let EB := Psi15 - 15 * psiO0 + 15 * uEcQ in
    if (capSb r rs && (0 <=? Yz) && (2 * Yz <=? m5) && winC PEn kc0 jc kk (Z.to_N Yz mod 4 ^ N.of_nat (S jc)) && (0 <=? y) &&
        (EX mod 15 =? 0) && (EB mod 15 =? 0))%bool
    then match up (6 + EX / 15) (y - EB / 15) z3 with
         | Some (Y3, z3') =>
           if B0 <=? Z.of_N (Y3 - 2) then Some (Z.to_N X, (removelast l, (Y3 - 2)%N, None, None), z3') else None
         | None => None
         end
    else None
  end.
Definition zoneOf (lv : option lst) (z3 : list lev) : list lev := match lv with None => z3 | Some s => lvOf P s :: z3 end.
Definition PreZ (r : Z) (lv : option lst) : Prop :=
  match lv with None => True | Some s => InvL P h c lam kap lo M s /\ First h c lam kap lo r (rsOf s) end.
Theorem upL_ok X r lv z3 Y1 lv' z3' : upL X r lv z3 = Some (Y1, lv', z3') -> PreZ r lv ->
  AscV P X r (zoneOf lv z3) Y1 (zoneOf (Some lv') z3') /\ InvL P h c lam kap lo M lv' /\
  match rsOf lv' with [] => True | x :: _ => x = r end.
Proof.
  unfold upL. destruct lv as [[[[rs Gx] oa] ob]|].
  - intros H [HI HF]. cbn [rsOf fst] in HF. destruct oa as [g|].
    + assert (EGx : Gx = L6).
      { destruct HI as [_ HG]. cbn [GI] in HG. rewrite EL6. destruct ob; destruct HG as [E _]; exact E. }
      subst Gx. destruct ob as [gf|].
      *
        cbv zeta in H.
        set (l := newLv r rs) in *. set (rl := last l 0) in *.
        set (psiEd := A * rl + PEt) in *. set (g4 := Z.of_N g - 4) in *.
        set (Yz := psiEd - g4 + PE8) in *. set (y := Z.of_N gf - ccU) in *.
        set (Psi15 := CDv - 30 * FFc * (psiEd - g4)) in *.
        set (EX := Psi15 + 15 * ((A + 1) * rl + OG - 3 - psiEd + g4) + 5 * (2 * FFc + 12 * Pcz + 55)) in *.
        set (EB := Psi15 - 15 * psiO0 + 15 * uEcQ) in *.
        set (X3 := 6 + EX / 15) in *. set (b3 := EB / 15) in *.
        match type of H with (if ?b then _ else _) = _ => destruct b eqn:Eb; [|discriminate] end.
        destruct (up X3 (y - b3) z3) as [[Y3 z3'']|] eqn:EU; [|discriminate].
        destruct (B0 <=? Z.of_N (Y3 - 2)) eqn:EB0'; [|discriminate]. apply Z.leb_le in EB0'.
        apply andb_prop in Eb as [Eb B7]. apply andb_prop in Eb as [Eb B6]. apply andb_prop in Eb as [Eb B5].
        apply andb_prop in Eb as [Eb B4]. apply andb_prop in Eb as [Eb B3]. apply andb_prop in Eb as [B1 B2].
        apply Z.leb_le in B2, B3, B5. apply Z.eqb_eq in B6, B7.
        assert (E1 : Z.to_N X = Y1) by congruence.
        assert (E2 : (removelast l, (Y3 - 2)%N, @None N, @None N) = lv') by congruence.
        assert (E3 : z3'' = z3') by congruence. clear H. rewrite <- E1, <- E2, <- E3.
        assert (EXd : 15 * (X3 - 6) = EX).
        { unfold X3. pose proof (Z.div_mod EX 15 ltac:(lia)) as DM. rewrite B6 in DM. clear - DM. lia. }
        assert (EBd : 15 * b3 = EB).
        { unfold b3. pose proof (Z.div_mod EB 15 ltac:(lia)) as DM. rewrite B7 in DM. clear - DM. lia. }
        pose proof (up_ok _ _ _ _ _ EU) as HN.
        rewrite EL6 in HI.
        pose proof (lv_carry P h c lam kap lo M ent k0 D0 HKc X r rs g gf z3 kc0 jc kk Y3 z3'' HI HF (capSb_ok r rs B1) Hdeb) as HA.
        cbv zeta in HA. rewrite <- newLv_eq in HA. fold l in HA. fold rl in HA.
        rewrite <- EA, <- EOG, <- EPEt, <- EPE8, <- Em5, <- ECD, <- EFF, <- EPcz, <- EpsiO, <- EuE, <- EPEn, <- EB0, <- EL6 in HA.
        fold psiEd g4 Yz Psi15 in HA.
        assert (Ey : Z.of_N gf - Z.of_nat (debc (2 * P + 3)) - U16' P = y) by (unfold y; rewrite EccU; clear; lia).
        rewrite Ey in HA.
        destruct (HA B2 B3 B4 B5 HU16 X3 b3 EXd EBd HN EB0') as (A1 & A2' & A3).
        split; [exact A1|]. split; [exact A2'|exact A3].
      *
        cbv zeta in H. destruct (capSb r rs) eqn:B1; [|discriminate].
        assert (E1 : Z.to_N X = Y1) by congruence.
        assert (E2 : (removelast (newLv r rs), Z.to_N ((A + 1) * last (newLv r rs) 0 + OG), @None N,
                      Some (Z.to_N (Z.of_N g - 4 - (A * last (newLv r rs) 0 + PEt - psiE0) - cOvv))) = lv') by congruence.
        assert (E3 : z3 = z3') by congruence. clear H. rewrite <- E1, <- E2, <- E3.
        rewrite EL6 in HI.
        pose proof (lv_merge P h c lam kap lo M ent k0 D0 HKc X r rs g z3 HI HF (capSb_ok r rs B1)) as HA.
        cbv zeta in HA. rewrite <- newLv_eq in HA.
        rewrite <- EA, <- EOG, <- EPEt, <- EpsiE, <- EcOv, <- EL6 in HA.
        destruct HA as (A1 & A2' & A3). split; [exact A1|]. split; [exact A2'|exact A3].
    +
      cbv zeta in H. destruct (capSb r rs) eqn:B1; [|discriminate].
      assert (E1 : Z.to_N X = Y1) by congruence.
      assert (E2 : (newLv r rs, L6, Some (Z.to_N (gz Gx + 4 * last (newLv r rs) 0 - K - UKv)), ob) = lv') by congruence.
      assert (E3 : z3 = z3') by congruence. clear H. rewrite <- E1, <- E2, <- E3.
      pose proof (lv_place P h c lam kap lo M ent k0 D0 HKc X r rs Gx ob z3 HI HF (capSb_ok r rs B1)) as HA.
      cbv zeta in HA. rewrite <- newLv_eq in HA. rewrite <- EK, <- EUK, <- EL6 in HA.
      destruct HA as (A1 & A2' & tl & A3). split; [exact A1|]. split; [exact A2'|].
      cbn [rsOf fst]. rewrite A3. reflexivity.
  -
    intros H _. destruct z3; [|discriminate].
    destruct ((0 <=? r) && (Z.max 4100 (MR + 4) <=? r - UKv))%bool eqn:Eb; [|discriminate].
    assert (E1 : Z.to_N X = Y1) by congruence.
    assert (E2 : (@nil Z, L6, Some (Z.to_N (r - UKv)), @None N) = lv') by congruence.
    assert (E3 : @nil lev = z3') by congruence. clear H. rewrite <- E1, <- E2, <- E3.
    apply andb_prop in Eb as [B1 B2]. apply Z.leb_le in B1, B2. rewrite EMR, EUK in B2.
    pose proof (lv_top P h c lam kap lo M ent k0 D0 HKc X r B1 B2) as HA. cbv zeta in HA.
    rewrite <- EUK, <- EL6 in HA. destruct HA as [A1 A2'].
    split; [exact A1|]. split; [exact A2'|exact I].
Qed.
End UpL.
