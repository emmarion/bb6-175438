From L3 Require Import b2_to_r6_sym c0_to_c0_closure c3_to_d28_climb d31_to_e16_pi e16_to_e16_chk e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall
 e30_to_e40_chk e39_to_e523_paid m1_to_m2_reent.
From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3b1_jump lin3e9_unit lin3e9_inv lin3e16_child lin3e19_cert lin3e27_geo lin3e15_ucls.
Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e9_inv lin3e16_child lin3e19_cert lin3e27_geo lin3e27_merge lin3e27_law
 lin3e27_cert lin3e27_inv lin3e34_tr lin3e39_link lin3e39_cyc lin3e15_ucls lin3e40_lvg.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma removelast_ne2 {A} (l : list A) n : length l = S (S n) -> removelast l <> [].
Proof. destruct l as [|x [|y0 t]]; cbn [length]; [discriminate|discriminate|]. intros _. change (removelast (x :: y0 :: t)) with (x :: removelast (y0 :: t)). discriminate. Qed.
Section CycG.
Variable cl : ucl.
Variables (P h : nat) (c lam kap lo M : Z) (ent : bool) (k0 : nat) (D0 : Z).
Hypothesis HKc : LvG cl P h c lam kap lo M ent k0 D0.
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
Theorem cycG_vals :
  last la 0 = reL u /\ last lb 0 = rbL u /\ last (removelast lb) 0 = scL (reL u) /\ last lc 0 = rcL u /\ last ld 0 = rdL u /\
  last (removelast ld) 0 = T4L u /\
  Z.of_N g3 = g3L u /\ Z.of_N gB = Z.of_N Gx + gfL u /\
  InvL P h c lam kap lo M (la, L6, Some g1, None) /\ InvL P h c lam kap lo M (removelast lb, own, None, Some gB) /\
  InvL P h c lam kap lo M (lc, L6, Some g3, Some gB) /\
  (exists tl, la = ra0 :: tl) /\ (exists tl, lc = rc0 :: tl) /\ lo <= last ld 0 <= M /\ ld <> [] /\
  TrGL h c lam kap lo M (removelast ld) /\ match removelast ld with [] => True | x :: _ => x = rd0 end.
Proof.
  destruct HI as [HT0 HG0]. cbn [fst] in HT0.
  destruct (lvG_place cl P h c lam kap lo M ent k0 D0 HKc 0 ra0 rs Gx None [] HI HFa HCa) as (_ & Ia & tla & Ela).
  fold la in Ia, Ela. fold g1 in Ia.
  assert (Hra : ra0 = lam * hd 0 rs + kap) by (exact (first_hd ra0 rs Hne HFa)).
  destruct HT0 as (_ & _ & HGeo0 & _).
  destruct (trR_geo_last lam kap K rs ra0 Hlam Hne HGeo0 Hra) as [La _]. fold (newL P ra0 rs) in La. fold la in La. fold u in La.
  destruct Ia as [HTa HGa]. cbn [fst] in HTa. cbn [GI] in HGa. destruct HGa as (_ & Hg1 & Hroom).
  assert (Ia : InvL P h c lam kap lo M (la, L6, Some g1, None)) by (split; [exact HTa|cbn [GI]; repeat split; assumption]).
  destruct (lvG_merge cl P h c lam kap lo M ent k0 D0 HKc 0 rb0 la g1 [] Ia HFb HCb) as (_ & Ib & _).
  fold lb in Ib. fold own gB in Ib.
  assert (Hla_ne : la <> []) by (rewrite Ela; discriminate).
  assert (Hrb : rb0 = lam * hd 0 la + kap) by (exact (first_hd rb0 la Hla_ne HFb)).
  destruct (proj2 (proj2 HTa)) as [HGeoa _].
  destruct (trR_geo_last lam kap K la rb0 Hlam Hla_ne HGeoa Hrb) as [Lb Lb']. fold (newL P rb0 la) in Lb, Lb'. fold lb in Lb, Lb'.
  rewrite La in Lb, Lb'. change (reL (reL u)) with (rbL u) in Lb.
  destruct (crossG_core cl P h c lam kap lo M ent k0 D0 HKc la rb0 L6 HTa HFb HCb HL6) as (_ & _ & _ & _ & _ & _ & Rb & _).
  fold lb in Rb.
  destruct Ib as [HTb HGb]. cbn [fst] in HTb. cbn [GI] in HGb.
  assert (Ib : InvL P h c lam kap lo M (removelast lb, own, None, Some gB)) by (split; [exact HTb|exact HGb]).
  destruct (lvG_place cl P h c lam kap lo M ent k0 D0 HKc 0 rc0 (removelast lb) own (Some gB) [] Ib HFc HCc) as (_ & Ic & tlc & Elc).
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
  destruct (crossG_core cl P h c lam kap lo M ent k0 D0 HKc lc rd0 L6 HTc HFd HCd HL6) as (_ & HTd & Hlen & _ & _ & _ & Rd & _ & _ & tld & Eld).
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
Theorem cycG_newborn (X2 b2 : Z) :
  let rl := last ld 0 in
  let psiEd := A * rl + PEv in
  let y := Z.of_N gB - Z.of_nat (debc (2 * P + 3)) - U16' P in
  let Psi15 := CD P - 30 * FF (2 * P + 3) * (psiEd - (Z.of_N g3 - 4)) in
  15 * (X2 - 6) = Psi15 + 15 * ((A + 1) * rl + OG - 3 - psiEd + (Z.of_N g3 - 4)) + 5 * (2 * FF (2 * P + 3) + 12 * Z.of_nat (2 * P + 3) + 55) ->
  15 * b2 = Psi15 - 15 * psiO0 + 15 * uEcQ ->
  15 * (X2 - 6) = EXL u /\ 15 * (y - b2) = 15 * Z.of_N Gx + phiL u.
Proof.
  
 Local Opaque lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e27_law.CD lin3e16_child.FF lin3e19_cert.debc lin3e16_chk.U16c lin3s3_fdesc.usedEndF lin3e9_unit.cQ Z.of_nat Z.pow.
 intros rl psiEd y Psi15 EX2 Eb2.
  destruct cycG_vals as (_ & _ & _ & _ & Ld & _ & Eg3 & EgB & _).
  unfold y, Psi15, psiEd, rl in *. rewrite Ld, Eg3 in EX2, Eb2. rewrite EgB. split.
  - rewrite EX2. unfold EXG, Psi15G. ring.
  - unfold phiG, EBG, Psi15G.
    replace (15 * (Z.of_N Gx + gfL u - Z.of_nat (debc (2 * P + 3)) - U16' P - b2))
      with (15 * (Z.of_N Gx + gfL u - Z.of_nat (debc (2 * P + 3)) - U16' P) - 15 * b2) by ring.
    rewrite Eb2. ring.
Qed.
Local Transparent lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e27_law.CD lin3e16_child.FF lin3e19_cert.debc lin3e16_chk.U16c lin3s3_fdesc.usedEndF lin3e9_unit.cQ Z.of_nat Z.pow.
End Cyc.
Variables (h' : nat) (c' lo' : Z).
Hypothesis Hres' : (kapL + (lamNext lam - 1) * c') mod mZ h' = 0.
Hypothesis EFf : FF (2 * P + 3) = 3 * Lf + 1.
Local Notation LinkI := (lin3e39_cyc.LinkI P lam kap h' c' lo').
Section Cyc2.
Variables (rs : list Z) (Gx : N) (ra0 rb0 rc0 rd0 r2 X2 b2 : Z).
Hypothesis HI : InvL P h c lam kap lo M (rs, Gx, None, None).
Hypothesis Hne : rs <> [].
Hypothesis HL : LinkI rs Gx r2.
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
Let rl := last ld 0.
Let psiEd := A * rl + PEv.
Let y := Z.of_N gB - Z.of_nat (debc (2 * P + 3)) - U16' P.
Let Psi15 := CD P - 30 * FF (2 * P + 3) * (psiEd - (Z.of_N g3 - 4)).
Hypothesis EX2 : 15 * (X2 - 6) = Psi15 + 15 * ((A + 1) * rl + OG - 3 - psiEd + (Z.of_N g3 - 4)) + 5 * (2 * FF (2 * P + 3) + 12 * Z.of_nat (2 * P + 3) + 55).
Hypothesis Eb2 : 15 * b2 = Psi15 - 15 * psiO0 + 15 * uEcQ.
Theorem link_newborn : y - b2 = r2.
Proof.
  destruct HL as (S0 & E2 & Hc & Hlo & Hv).
  destruct (cycG_newborn rs Gx ra0 rb0 rc0 rd0 HI Hne HFa HCa HFb HCb HFc HCc HFd HCd X2 b2 EX2 Eb2) as [EX Er].
  fold la g1 lb gB y in Er. clear - Er E2. lia.
Qed.
Theorem link_next : 2 <= X2 -> LinkI (removelast ld) (Z.to_N X2 - 2)%N (lamNext lam * r2 + kapL).
Proof.
  intro HX2. destruct HL as (S0 & E2 & Hc & Hlo & Hv).
  destruct (cycG_vals rs Gx ra0 rb0 rc0 rd0 HI Hne HFa HCa HFb HCb HFc HCc HFd HCd) as (_ & _ & _ & _ & _ & LT & _).
  fold la lb lc ld in LT.
  destruct (cycG_newborn rs Gx ra0 rb0 rc0 rd0 HI Hne HFa HCa HFb HCb HFc HCc HFd HCd X2 b2 EX2 Eb2) as [EX Er].
  assert (EN : Z.of_N (Z.to_N X2 - 2) = X2 - 2) by (clear - HX2; lia).
  unfold lin3e39_cyc.LinkI. rewrite LT, EN.
  split; [exact (sh0G_next lam kap K UKv A OG PEv (CD P) (FF (2 * P + 3)) (Z.of_nat (2 * P + 3)) (last rs 0) X2 EX)|].
  split; [exact (link_eqG lam kap K UKv A OG PEv psiE0 cOvv (CD P) (FF (2 * P + 3)) (Z.of_nat (2 * P + 3)) psiO0 uEcQ ccU Lf EFf
                   (last rs 0) (Z.of_N Gx) r2 X2 S0 E2 EX)|].
  split; [exact (res_affL (mZ h') c' (lamNext lam) kapL r2 (mZ_pos h') Hc Hres')|].
  assert (HL0 : 0 <= lamNext lam) by (unfold lamNext; apply Z.pow_even_nonneg; exists 1; reflexivity).
  assert (Ev : vL (lamNext lam) kapL (lamNext lam * r2 + kapL) = lamNext lam * vL (lamNext lam) kapL r2) by (unfold vL; ring).
  split.
  - assert (E : lamNext lam * r2 + kapL = r2 + vL (lamNext lam) kapL r2) by (unfold vL; ring). rewrite E. clear - Hlo Hv. lia.
  - rewrite Ev. apply Z.mul_nonneg_nonneg; assumption.
Qed.
Lemma link_ne : removelast ld <> [].
Proof.
  destruct (cycG_vals rs Gx ra0 rb0 rc0 rd0 HI Hne HFa HCa HFb HCb HFc HCc HFd HCd)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ic & _ & (tlc & Elc) & _).
  fold la lb lc in Ic, Elc. destruct Ic as [HTc _]. cbn [fst] in HTc.
  destruct (crossG_core cl P h c lam kap lo M ent k0 D0 HKc lc rd0 L6 HTc HFd HCd HL6) as (_ & _ & Hlen & _).
  assert (E : length lc = S (length tlc)) by (rewrite Elc; reflexivity).
  apply (removelast_ne2 _ (length tlc)). fold ld in Hlen. rewrite Hlen, E. reflexivity.
Qed.
End Cyc2.
Definition plS (r : Z) (rs : list Z) (Gx : N) (ob : option N) : lst :=
  (newL P r rs, L6, Some (Z.to_N (gz Gx + 4 * last (newL P r rs) 0 - K - UKv)), ob).
Definition mgS (r : Z) (rs : list Z) (g : N) : lst :=
  (removelast (newL P r rs), Z.to_N ((A + 1) * last (newL P r rs) 0 + OG), None,
   Some (Z.to_N (Z.of_N g - 4 - (A * last (newL P r rs) 0 + PEv - psiE0) - cOvv))).
Definition g1S (ra0 : Z) (rs : list Z) (Gx : N) : N := Z.to_N (gz Gx + 4 * last (newL P ra0 rs) 0 - K - UKv).
Definition ownS (rb0 : Z) (la : list Z) : N := Z.to_N ((A + 1) * last (newL P rb0 la) 0 + OG).
Definition gBS (rb0 : Z) (la : list Z) (g1 : N) : N := Z.to_N (Z.of_N g1 - 4 - (A * last (newL P rb0 la) 0 + PEv - psiE0) - cOvv).
Definition LinkD (s : lst) (r2 : Z) : Prop :=
  exists rs Gx, InvL P h c lam kap lo M (rs, Gx, None, None) /\ rs <> [] /\ LinkI rs Gx r2 /\
  (s = (rs, Gx, None, None) \/
   exists ra0, First h c lam kap lo ra0 rs /\ capS lam kap M ra0 rs /\
   (s = plS ra0 rs Gx None \/
    exists rb0, First h c lam kap lo rb0 (newL P ra0 rs) /\ capS lam kap M rb0 (newL P ra0 rs) /\
    (s = mgS rb0 (newL P ra0 rs) (g1S ra0 rs Gx) \/
     exists rc0, First h c lam kap lo rc0 (removelast (newL P rb0 (newL P ra0 rs))) /\
                 capS lam kap M rc0 (removelast (newL P rb0 (newL P ra0 rs))) /\
       s = plS rc0 (removelast (newL P rb0 (newL P ra0 rs))) (ownS rb0 (newL P ra0 rs)) (Some (gBS rb0 (newL P ra0 rs) (g1S ra0 rs Gx)))))).
Lemma linkD_0 rs Gx r2 : InvL P h c lam kap lo M (rs, Gx, None, None) -> rs <> [] -> LinkI rs Gx r2 -> LinkD (rs, Gx, None, None) r2.
Proof. intros HI Hne HL. exists rs, Gx. split; [exact HI|]. split; [exact Hne|]. split; [exact HL|]. left. reflexivity. Qed.
Lemma linkD_place0 rs Gx r2 r : LinkD (rs, Gx, None, None) r2 -> First h c lam kap lo r rs -> capS lam kap M r rs ->
  LinkD (plS r rs Gx None) r2.
Proof.
  intros (rs0 & Gx0 & HI & Hne & HL & HD) HF HC.
  destruct HD as [E|(ra0 & _ & _ & [E|(rb0 & _ & _ & [E|(rc0 & _ & _ & E)])])].
  - assert (E1 : rs = rs0) by congruence. assert (E2 : Gx = Gx0) by congruence. subst rs0 Gx0.
    exists rs, Gx. split; [exact HI|]. split; [exact Hne|]. split; [exact HL|]. right. exists r. split; [exact HF|]. split; [exact HC|].
    left. reflexivity.
  - unfold plS in E. discriminate E.
  - unfold mgS in E. discriminate E.
  - unfold plS in E. discriminate E.
Qed.
Lemma linkD_merge rs G g r2 r : LinkD (rs, G, Some g, None) r2 -> First h c lam kap lo r rs -> capS lam kap M r rs ->
  LinkD (mgS r rs g) r2.
Proof.
  intros (rs0 & Gx0 & HI & Hne & HL & HD) HF HC.
  destruct HD as [E|(ra0 & HFa & HCa & [E|(rb0 & _ & _ & [E|(rc0 & _ & _ & E)])])].
  - discriminate E.
  - unfold plS in E. assert (E1 : rs = newL P ra0 rs0) by congruence.
    assert (E2 : g = g1S ra0 rs0 Gx0) by (unfold g1S; congruence). subst rs g.
    exists rs0, Gx0. split; [exact HI|]. split; [exact Hne|]. split; [exact HL|]. right. exists ra0. split; [exact HFa|]. split; [exact HCa|].
    right. exists r. split; [exact HF|]. split; [exact HC|]. left. reflexivity.
  - unfold mgS in E. discriminate E.
  - unfold plS in E. discriminate E.
Qed.
Lemma linkD_place2 rs Gx gf r2 r : LinkD (rs, Gx, None, Some gf) r2 -> First h c lam kap lo r rs -> capS lam kap M r rs ->
  LinkD (plS r rs Gx (Some gf)) r2.
Proof.
  intros (rs0 & Gx0 & HI & Hne & HL & HD) HF HC.
  destruct HD as [E|(ra0 & HFa & HCa & [E|(rb0 & HFb & HCb & [E|(rc0 & _ & _ & E)])])].
  - discriminate E.
  - unfold plS in E. discriminate E.
  - unfold mgS in E. assert (E1 : rs = removelast (newL P rb0 (newL P ra0 rs0))) by congruence.
    assert (E2 : Gx = ownS rb0 (newL P ra0 rs0)) by (unfold ownS; congruence).
    assert (E3 : gf = gBS rb0 (newL P ra0 rs0) (g1S ra0 rs0 Gx0)) by (unfold gBS; congruence). subst rs Gx gf.
    exists rs0, Gx0. split; [exact HI|]. split; [exact Hne|]. split; [exact HL|]. right. exists ra0. split; [exact HFa|]. split; [exact HCa|].
    right. exists rb0. split; [exact HFb|]. split; [exact HCb|]. right. exists r. split; [exact HF|]. split; [exact HC|]. reflexivity.
  - unfold plS in E. discriminate E.
Qed.
Theorem linkD_carry rs G g gf r2 r X2 b2 : LinkD (rs, G, Some g, Some gf) r2 -> First h c lam kap lo r rs -> capS lam kap M r rs ->
  let l := newL P r rs in
  let rl := last l 0 in
  let psiEd := A * rl + PEv in
  let y := Z.of_N gf - Z.of_nat (debc (2 * P + 3)) - U16' P in
  let Psi15 := CD P - 30 * FF (2 * P + 3) * (psiEd - (Z.of_N g - 4)) in
  15 * (X2 - 6) = Psi15 + 15 * ((A + 1) * rl + OG - 3 - psiEd + (Z.of_N g - 4)) + 5 * (2 * FF (2 * P + 3) + 12 * Z.of_nat (2 * P + 3) + 55) ->
  15 * b2 = Psi15 - 15 * psiO0 + 15 * uEcQ ->
  y - b2 = r2 /\
  (2 <= X2 -> InvL P h c lam kap lo M (removelast l, (Z.to_N X2 - 2)%N, None, None) ->
   LinkD (removelast l, (Z.to_N X2 - 2)%N, None, None) (lamNext lam * r2 + kapL)).
Proof.
  intros (rs0 & Gx0 & HI & Hne & HL & HD) HF HC l rl psiEd y Psi15 EX2 Eb2.
  destruct HD as [E|(ra0 & HFa & HCa & [E|(rb0 & HFb & HCb & [E|(rc0 & HFc & HCc & E)])])].
  - discriminate E.
  - unfold plS in E. discriminate E.
  - unfold mgS in E. discriminate E.
  - unfold plS in E.
    assert (E1 : rs = newL P rc0 (removelast (newL P rb0 (newL P ra0 rs0)))) by congruence.
    assert (E2 : g = Z.to_N (gz (ownS rb0 (newL P ra0 rs0)) + 4 * last (newL P rc0 (removelast (newL P rb0 (newL P ra0 rs0)))) 0 - K - UKv))
      by congruence.
    assert (E3 : gf = gBS rb0 (newL P ra0 rs0) (g1S ra0 rs0 Gx0)) by congruence.
    clear E. unfold y, Psi15, psiEd, rl, l in *. clear y Psi15 psiEd rl l. subst rs g gf. unfold ownS, gBS, g1S in *. split.
    + exact (link_newborn rs0 Gx0 ra0 rb0 rc0 r r2 X2 b2 HI Hne HL HFa HCa HFb HCb HFc HCc HF HC EX2 Eb2).
    + intros HX2 HIn.
      apply linkD_0; [exact HIn| |].
      * exact (link_ne rs0 Gx0 ra0 rb0 rc0 r HI Hne HFa HCa HFb HCb HFc HCc HF HC).
      * exact (link_next rs0 Gx0 ra0 rb0 rc0 r r2 X2 b2 HI Hne HL HFa HCa HFb HCb HFc HCc HF HC EX2 Eb2 HX2).
Qed.
Definition linkR (rs : list Z) (Gx : N) : Z := (15 * Z.of_N Gx + phiL (last rs 0)) / 15.
Definition linkGB (rs : list Z) (Gx : N) : bool :=
  match rs with
  | [] => false
  | _ :: _ =>
    (sh0GB lam kap K UKv A OG PEv (CD P) (FF (2 * P + 3)) (Z.of_nat (2 * P + 3)) (last rs 0) (Z.of_N Gx) &&
     ((15 * Z.of_N Gx + phiL (last rs 0)) mod 15 =? 0) && (linkR rs Gx mod mZ h' =? c') && (lo' <=? linkR rs Gx) &&
     (0 <=? vL (lamNext lam) kapL (linkR rs Gx)))%bool
  end.
Lemma linkGB_ok rs Gx : linkGB rs Gx = true -> rs <> [] /\ LinkI rs Gx (linkR rs Gx).
Proof.
  unfold linkGB. destruct rs as [|x tl]; [discriminate|]. intro H. split; [discriminate|].
  apply andb_prop in H as [H B5]. apply andb_prop in H as [H B4]. apply andb_prop in H as [H B3]. apply andb_prop in H as [B1 B2].
  apply Z.eqb_eq in B2, B3. apply Z.leb_le in B4, B5.
  unfold lin3e39_cyc.LinkI. split; [exact (sh0GB_ok _ _ _ _ _ _ _ _ _ _ _ _ B1)|].
  split; [|split; [exact B3|split; [exact B4|exact B5]]].
  unfold linkR. pose proof (Z.div_mod (15 * Z.of_N Gx + phiL (last (x :: tl) 0)) 15 ltac:(lia)) as DM. rewrite B2 in DM.
  revert DM. generalize ((15 * Z.of_N Gx + phiL (last (x :: tl) 0)) / 15), (phiL (last (x :: tl) 0)). clear. intros. lia.
Qed.
End CycG.
