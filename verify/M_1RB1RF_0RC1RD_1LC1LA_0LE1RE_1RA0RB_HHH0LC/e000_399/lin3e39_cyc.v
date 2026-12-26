From L3 Require lin3d25_window lin3e0_fastphi lin3s3_fdesc lin3s6_kd.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e8_arith lin3e9_unit lin3e9_inv lin3e16_child lin3e19_cert lin3e27_geo lin3e27_merge lin3e27_law lin3e27_inv lin3e34_tr lin3e39_link.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma last_map_ne {A B} (f : A -> B) (d : A) (d' : B) : forall l, l <> [] -> last (map f l) d' = f (last l d).
Proof.
  induction l as [|x l IH]; intro H; [congruence|]. destruct l as [|y l]; [reflexivity|].
  change (last (map f (x :: y :: l)) d') with (last (map f (y :: l)) d'). change (last (x :: y :: l) d) with (last (y :: l) d).
  apply IH. discriminate.
Qed.
Lemma trR_geo lam kap K : 2 <= lam -> forall rs r, rs <> [] -> GeoL lam kap rs -> r = lam * hd 0 rs + kap ->
  trR K r (map (gOut K) rs) = map (scG lam kap) rs ++ [reG lam kap (last rs 0)].
Proof.
  intro Hl. induction rs as [|x rs IH]; intros r Hne HG Hr; [congruence|]. destruct rs as [|y tl].
  - cbn [map trR app last hd] in *. unfold scG, reG, gOut, muL. subst r. f_equal. f_equal. ring.
  - cbn [hd] in Hr. destruct HG as [H1 HG].
    change (trR K r (map (gOut K) (x :: y :: tl))) with (r :: trR K (gOut K x + 4 * r - K) (map (gOut K) (y :: tl))).
    change (last (x :: y :: tl) 0) with (last (y :: tl) 0).
    rewrite (IH (gOut K x + 4 * r - K) ltac:(discriminate) HG).
    + cbn [map app]. unfold scG at 1. rewrite Hr. reflexivity.
    + cbn [hd]. assert (E : (lam - 1) * (gOut K x + 4 * r - K) = (lam - 1) * (lam * y + kap)).
      { subst r. unfold gOut. unfold vL, muL in H1. clear - H1.
        replace ((lam - 1) * (K - 3 * x + 4 * (lam * x + kap) - K)) with ((4 * lam - 3) * ((lam - 1) * x + kap) - kap) by ring.
        rewrite <- H1. ring. }
      apply Z.mul_reg_l in E; [exact E|clear - Hl; lia].
Qed.
Lemma trR_geo_last lam kap K rs r : 2 <= lam -> rs <> [] -> GeoL lam kap rs -> r = lam * hd 0 rs + kap ->
  last (trR K r (map (gOut K) rs)) 0 = reG lam kap (last rs 0) /\
  last (removelast (trR K r (map (gOut K) rs))) 0 = scG lam kap (last rs 0).
Proof.
  intros Hl Hne HG Hr. rewrite (trR_geo lam kap K Hl rs r Hne HG Hr). split.
  - apply last_last.
  - rewrite removelast_last. apply last_map_ne. exact Hne.
Qed.
Section CycL.
Variables (P h : nat) (c lam kap lo M : Z) (ent : bool) (k0 : nat) (D0 : Z).
Hypothesis HKc : LvK P h c lam kap lo M ent k0 D0.
Local Notation A := (128 * 4 ^ Z.of_nat P).
Local Notation L6 := (6 * lin3e0_fastphi.LpF P)%N.
Local Notation K := (KR P).
Local Notation UKv := (lin3d25_window.UoN P + lin3s6_kd.KdC P).
Local Notation OG := (OGc (S P) (KR P) true).
Local Notation PEv := (PEc (S P) (KR P) true).
Local Notation psiE0 := (psi (FE (2 * S P + 2) tE) 0).
Local Notation cOvv := (Z.of_nat (cOv (2 * S P + 2))).
Local Notation psiO0 := (psi (FO (2 * (2 * P + 3) + 3) tE) 0).
Local Notation uEcQ := (Z.of_nat (lin3s3_fdesc.usedEndF (2 * (2 * P + 3) + 3) t1) + Z.of_nat (cQ (2 * (2 * P + 3) + 3))).
Local Notation ccU := (Z.of_nat (debc (2 * P + 3)) + U16' P).
Local Notation Lf := (Z.of_N (LpN (2 * P + 4))).
Local Notation reL := (reG lam kap).
Local Notation scL := (scG lam kap).
Local Notation rbL := (rbG lam kap).
Local Notation rcL := (rcG lam kap).
Local Notation rdL := (rdG lam kap).
Local Notation T4L := (T4G lam kap).
Local Notation g3L := (g3G lam kap K UKv A OG).
Local Notation gfL := (gfG lam kap K UKv A PEv psiE0 cOvv).
Local Notation EXL := (EXG lam kap K UKv A OG PEv (CD P) (FF (2 * P + 3)) (Z.of_nat (2 * P + 3))).
Local Notation phiL := (phiG lam kap K UKv A OG PEv psiE0 cOvv (CD P) (FF (2 * P + 3)) psiO0 uEcQ ccU).
Local Notation Sh0L := (Sh0G lam kap K UKv A OG PEv (CD P) (FF (2 * P + 3)) (Z.of_nat (2 * P + 3))).
Local Notation kapL := (kapN lam kap K UKv OG PEv psiE0 cOvv (Z.of_nat (2 * P + 3)) psiO0 uEcQ ccU Lf).
Let Hlam : 2 <= lam. Proof. exact (proj1 (proj2 HKc)). Qed.
Let Hlo0 : 0 <= lo. Proof. exact (proj1 (proj2 (proj2 (proj2 HKc)))). Qed.
Let HL6 : (4096 <= L6)%N.
Proof. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc)))))))))))))). Qed.
Lemma first_hd r rs : rs <> [] -> First h c lam kap lo r rs -> r = lam * hd 0 rs + kap.
Proof. intros Hne (_ & _ & H). destruct rs as [|r0 tl]; [congruence|exact H]. Qed.
Section Cyc.
Variables (rs : list Z) (Gx : N) (ra0 rb0 rc0 rd0 : Z).
Hypothesis HI : InvL P h c lam kap lo M (rs, Gx, None, None).
Hypothesis Hne : rs <> [].
Let la := newL P ra0 rs.
Let g1 := Z.to_N (gz Gx + 4 * last la 0 - K - UKv).
Hypothesis HFa : First h c lam kap lo ra0 rs.
Hypothesis HCa : capS lam kap M ra0 rs.
Let lb := newL P rb0 la.
Let own := Z.to_N ((A + 1) * last lb 0 + OG).
Let gB := Z.to_N (Z.of_N g1 - 4 - (A * last lb 0 + PEv - psiE0) - cOvv).
Hypothesis HFb : First h c lam kap lo rb0 la.
Hypothesis HCb : capS lam kap M rb0 la.
Let lc := newL P rc0 (removelast lb).
Let g3 := Z.to_N (gz own + 4 * last lc 0 - K - UKv).
Hypothesis HFc : First h c lam kap lo rc0 (removelast lb).
Hypothesis HCc : capS lam kap M rc0 (removelast lb).
Let ld := newL P rd0 lc.
Hypothesis HFd : First h c lam kap lo rd0 lc.
Hypothesis HCd : capS lam kap M rd0 lc.
Let u := last rs 0.
Theorem cycL_vals :
  last la 0 = reL u /\ last lb 0 = rbL u /\ last (removelast lb) 0 = scL (reL u) /\ last lc 0 = rcL u /\ last ld 0 = rdL u /\
  last (removelast ld) 0 = T4L u /\
  Z.of_N g3 = g3L u /\ Z.of_N gB = Z.of_N Gx + gfL u /\
  InvL P h c lam kap lo M (la, L6, Some g1, None) /\ InvL P h c lam kap lo M (removelast lb, own, None, Some gB) /\
  InvL P h c lam kap lo M (lc, L6, Some g3, Some gB) /\
  (exists tl, la = ra0 :: tl) /\ (exists tl, lc = rc0 :: tl) /\ lo <= last ld 0 <= M /\ ld <> [] /\
  TrGL h c lam kap lo M (removelast ld) /\ match removelast ld with [] => True | x :: _ => x = rd0 end.
Proof.
  destruct HI as [HT0 HG0]. cbn [fst] in HT0.
  destruct (lv_place P h c lam kap lo M ent k0 D0 HKc 0 ra0 rs Gx None [] HI HFa HCa) as (_ & Ia & tla & Ela).
  fold la in Ia, Ela. fold g1 in Ia.
  assert (Hra : ra0 = lam * hd 0 rs + kap) by (exact (first_hd ra0 rs Hne HFa)).
  destruct HT0 as (_ & _ & HGeo0 & _).
  destruct (trR_geo_last lam kap K rs ra0 Hlam Hne HGeo0 Hra) as [La _]. fold (newL P ra0 rs) in La. fold la in La. fold u in La.
  destruct Ia as [HTa HGa]. cbn [fst] in HTa. cbn [GI] in HGa. destruct HGa as (_ & Hg1 & Hroom).
  assert (Ia : InvL P h c lam kap lo M (la, L6, Some g1, None)) by (split; [exact HTa|cbn [GI]; repeat split; assumption]).
  destruct (lv_merge P h c lam kap lo M ent k0 D0 HKc 0 rb0 la g1 [] Ia HFb HCb) as (_ & Ib & _).
  fold lb in Ib. fold own gB in Ib.
  assert (Hla_ne : la <> []) by (rewrite Ela; discriminate).
  assert (Hrb : rb0 = lam * hd 0 la + kap) by (exact (first_hd rb0 la Hla_ne HFb)).
  destruct (proj2 (proj2 HTa)) as [HGeoa _].
  destruct (trR_geo_last lam kap K la rb0 Hlam Hla_ne HGeoa Hrb) as [Lb Lb']. fold (newL P rb0 la) in Lb, Lb'. fold lb in Lb, Lb'.
  rewrite La in Lb, Lb'. change (reL (reL u)) with (rbL u) in Lb.
  destruct (cross_core P h c lam kap lo M ent k0 D0 HKc la rb0 L6 HTa HFb HCb HL6) as (_ & _ & _ & _ & _ & _ & Rb & _).
  fold lb in Rb.
  destruct Ib as [HTb HGb]. cbn [fst] in HTb. cbn [GI] in HGb.
  assert (Ib : InvL P h c lam kap lo M (removelast lb, own, None, Some gB)) by (split; [exact HTb|exact HGb]).
  destruct (lv_place P h c lam kap lo M ent k0 D0 HKc 0 rc0 (removelast lb) own (Some gB) [] Ib HFc HCc) as (_ & Ic & tlc & Elc).
  fold lc in Ic, Elc. fold g3 in Ic.
  assert (Hrl_ne : removelast lb <> []).
  { unfold lb, newL. rewrite (trR_geo lam kap K Hlam la rb0 Hla_ne HGeoa Hrb), removelast_last.
    rewrite Ela. discriminate. }
  assert (Hrc : rc0 = lam * hd 0 (removelast lb) + kap) by (exact (first_hd rc0 (removelast lb) Hrl_ne HFc)).
  destruct (proj2 (proj2 HTb)) as [HGeob _].
  destruct (trR_geo_last lam kap K (removelast lb) rc0 Hlam Hrl_ne HGeob Hrc) as [Lc _].
  fold (newL P rc0 (removelast lb)) in Lc. fold lc in Lc. rewrite Lb' in Lc. change (reL (scL (reL u))) with (rcL u) in Lc.
  destruct Ic as [HTc HGc]. cbn [fst] in HTc. cbn [GI] in HGc. destruct HGc as (_ & Hg3).
  assert (Ic : InvL P h c lam kap lo M (lc, L6, Some g3, Some gB)) by (split; [exact HTc|cbn [GI]; split; [reflexivity|exact Hg3]]).
  assert (Hlc_ne : lc <> []) by (rewrite Elc; discriminate).
  assert (Hrd : rd0 = lam * hd 0 lc + kap) by (exact (first_hd rd0 lc Hlc_ne HFd)).
  destruct (proj2 (proj2 HTc)) as [HGeoc _].
  destruct (trR_geo_last lam kap K lc rd0 Hlam Hlc_ne HGeoc Hrd) as [Ld Ld']. fold (newL P rd0 lc) in Ld, Ld'. fold ld in Ld, Ld'.
  rewrite Lc in Ld, Ld'. change (reL (rcL u)) with (rdL u) in Ld. change (scL (rcL u)) with (T4L u) in Ld'.
  destruct (cross_core P h c lam kap lo M ent k0 D0 HKc lc rd0 L6 HTc HFd HCd HL6) as (_ & HTd & Hlen & _ & _ & _ & Rd & _ & _ & tld & Eld).
  fold ld in HTd, Hlen, Rd, Eld.
  assert (Eown : Z.of_N own = (A + 1) * rbL u + OG).
  { cbn [GI] in HGb. unfold own in HGb |- *. rewrite Lb in HGb |- *.
    pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc))))))))))))) as HKU.
    revert HGb HKU. generalize ((A + 1) * rbL u + OG), K, UKv. clear. intros x k uk H1 H2. lia. }
  assert (Eg3 : Z.of_N g3 = g3L u).
  { unfold g3 in Hg3 |- *. unfold gz in Hg3 |- *. rewrite Eown, Lc in Hg3 |- *. unfold g3G.
    replace ((A + 1) * rbL u + OG - 4 - K + 4 * rcL u - UKv) with ((A + 1) * rbL u + OG - 4 + 4 * rcL u - K - UKv) by ring.
    revert Hg3. generalize ((A + 1) * rbL u + OG - 4 + 4 * rcL u - K - UKv). clear. intros x H. lia. }
  assert (Eg1 : Z.of_N g1 = Z.of_N Gx - 4 + 4 * reL u - K - UKv).
  { unfold g1 in Hg1 |- *. unfold gz in Hg1 |- *. rewrite La in Hg1 |- *.
    revert Hg1. generalize (Z.of_N Gx - 4 + 4 * reL u - K - UKv). clear. intros x H. lia. }
  assert (EgB : Z.of_N gB = Z.of_N Gx + gfL u).
  { unfold gB. rewrite Lb. rewrite Lb in Rb. unfold gfG.
    assert (HA0 : 0 <= A) by (assert (0 <= 4 ^ Z.of_nat P) by (apply Z.pow_nonneg; lia); lia).
    assert (HArb : A * rbL u <= A * M) by (apply Z.mul_le_mono_nonneg_l; [exact HA0|exact (proj2 Rb)]).
    revert Hroom HArb Eg1. unfold MRof.
    generalize (A * rbL u), (A * M), psiE0, (cOv (2 * S P + 2)), PEv, (Z.of_N g1), (reL u), K, UKv, (Z.of_N Gx). clear.
    intros a am p0 cv pe g1 re k uk gx H1 H2 H3. lia. }
  refine (conj La (conj Lb (conj Lb' (conj Lc (conj Ld (conj Ld' (conj Eg3 (conj EgB (conj Ia (conj Ib (conj Ic
           (conj (ex_intro _ tla Ela) (conj (ex_intro _ tlc Elc) (conj Rd (conj _ (conj _ _)))))))))))))))).
  - rewrite Eld. discriminate.
  - rewrite removelast_firstn_len. apply TrGL_firstn. exact HTd.
  - rewrite Eld. apply hd_removelast.
Qed.
Theorem cycL_newborn (X2 b2 : Z) :
  let rl := last ld 0 in
  let psiEd := A * rl + PEv in
  let y := Z.of_N gB - Z.of_nat (debc (2 * P + 3)) - U16' P in
  let Psi15 := CD P - 30 * FF (2 * P + 3) * (psiEd - (Z.of_N g3 - 4)) in
  15 * (X2 - 6) = Psi15 + 15 * ((A + 1) * rl + OG - 3 - psiEd + (Z.of_N g3 - 4)) + 5 * (2 * FF (2 * P + 3) + 12 * Z.of_nat (2 * P + 3) + 55) ->
  15 * b2 = Psi15 - 15 * psiO0 + 15 * uEcQ ->
  15 * (X2 - 6) = EXL u /\ 15 * (y - b2) = 15 * Z.of_N Gx + phiL u.
Proof.
  
 Local Opaque L3.lin3e9_unit.KR L3.lin3r13_psi.psi L3.lin3e27_merge.OGc L3.lin3e27_merge.PEc L3.lin3m2_ahalf.cOv L3.lin3e0_fastphi.LpF L3.lin3e27_law.CD L3.lin3e16_child.FF L3.lin3e19_cert.debc L3.lin3e16_chk.U16c L3.lin3s3_fdesc.usedEndF L3.lin3e9_unit.cQ Z.of_nat Z.pow.
 intros rl psiEd y Psi15 EX2 Eb2.
  destruct cycL_vals as (_ & _ & _ & _ & Ld & _ & Eg3 & EgB & _).
  unfold y, Psi15, psiEd, rl in *. rewrite Ld, Eg3 in EX2, Eb2. rewrite EgB. split.
  - rewrite EX2. unfold EXG, Psi15G. ring.
  - unfold phiG, EBG, Psi15G.
    replace (15 * (Z.of_N Gx + gfL u - Z.of_nat (debc (2 * P + 3)) - U16' P - b2))
      with (15 * (Z.of_N Gx + gfL u - Z.of_nat (debc (2 * P + 3)) - U16' P) - 15 * b2) by ring.
    rewrite Eb2. ring.
Qed.
Local Transparent L3.lin3e9_unit.KR L3.lin3r13_psi.psi L3.lin3e27_merge.OGc L3.lin3e27_merge.PEc L3.lin3m2_ahalf.cOv L3.lin3e0_fastphi.LpF L3.lin3e27_law.CD L3.lin3e16_child.FF L3.lin3e19_cert.debc L3.lin3e16_chk.U16c L3.lin3s3_fdesc.usedEndF L3.lin3e9_unit.cQ Z.of_nat Z.pow.
End Cyc.
Variables (h' : nat) (c' lo' : Z).
Hypothesis Hres' : (kapL + (lamNext lam - 1) * c') mod mZ h' = 0.
Hypothesis EFf : FF (2 * P + 3) = 3 * Lf + 1.
Definition LinkI (rs : list Z) (Gx : N) (r2 : Z) : Prop :=
  Sh0L (last rs 0) (Z.of_N Gx) /\ 15 * r2 = 15 * Z.of_N Gx + phiL (last rs 0) /\ r2 mod mZ h' = c' /\ lo' <= r2 /\
  0 <= vL (lamNext lam) kapL r2.
Theorem link_first rs Gx r2 rs' : LinkI rs Gx r2 -> match rs' with [] => True | x :: _ => r2 = lamNext lam * x + kapL end ->
  First h' c' (lamNext lam) kapL lo' r2 rs'.
Proof.
  intros (_ & _ & Hc & Hlo & Hv) Hh. split; [exact Hc|]. split; [exact Hlo|]. destruct rs' as [|x tl]; [exact Hv|exact Hh].
Qed.
End CycL.
