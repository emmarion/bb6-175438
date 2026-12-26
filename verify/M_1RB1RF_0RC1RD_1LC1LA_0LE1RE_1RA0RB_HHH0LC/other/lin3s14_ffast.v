From BusyCoq Require BB62.
From L3 Require lin3e0_fastphi lin3s3_ret lin3s9_fresh lin3s9_tok.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s10_phi lin3s10_lm lin3s7_blk lin3s13_fdacc lin3s14_ltape lin3s14_fdesc.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Definition fbA (q p : nat) : N :=
  N.of_nat (q - p) + cellsW (blkN p (LpN p - (1 + N.of_nat (q - p)))).
Definition fbB (q p : nat) : N :=
  N.of_nat (q - p) + cellsW (blkN p (LpN p - (3 + N.of_nat (q - p)))).
Definition fbC (q p : nat) : N :=
  if snd (rnd (blkN p (LpN p - (2 + (N.of_nat (q - p) - 1))))) then 4 else 0.
Lemma freshB_eq q p : lin3s9_fresh.freshB q p = (N.shiftl 1 (N.of_nat (2 * q + 3)) - 6 + fbA q p - fbB q p + fbC q p)%N.
Proof. reflexivity. Qed.
Definition dB (q p : nat) : Z := (Z.of_N (fbA q p) - Z.of_N (fbB q p) + Z.of_N (fbC q p) - 6)%Z.
Lemma freshB_split q p : (N.log2 (fbB q p + 6) < N.of_nat (2 * q + 3))%N ->
  Z.of_N (lin3s9_fresh.freshB q p) = (2 ^ Z.of_nat (2 * q + 3) + dB q p)%Z /\ (0 < 2 ^ Z.of_nat (2 * q + 3) + dB q p)%Z.
Proof.
  intro H. apply N.log2_lt_pow2 in H; [|lia].
  rewrite freshB_eq, N.shiftl_1_l. unfold dB.
  assert (E : Z.of_N (2 ^ N.of_nat (2 * q + 3)) = (2 ^ Z.of_nat (2 * q + 3))%Z)
    by (rewrite N2Z.inj_pow, nat_N_Z; reflexivity).
  set (P := (2 ^ N.of_nat (2 * q + 3))%N) in *. set (Pz := (2 ^ Z.of_nat (2 * q + 3))%Z) in *.
  assert (H8 : (8 <= P)%N).
  { unfold P. replace (N.of_nat (2 * q + 3)) with (3 + N.of_nat (2 * q))%N by lia.
    rewrite N.pow_add_r. pose proof (N.pow_nonzero 2 (N.of_nat (2 * q)) ltac:(lia)). lia. }
  lia.
Qed.
Definition lvlD (q : nat) : option Z :=
  match lin3s9_fresh.findp 64 1 q with
  | Some p => if N.ltb (N.log2 (fbB q p + 6)) (N.of_nat (2 * q + 3)) then Some (dB q p) else None
  | None => None
  end.
Fixpoint freshD (fuel q : nat) : option Z :=
  if Nat.ltb q 2 then Some 0%Z else
  match fuel with
  | O => None
  | S f => match lvlD q, freshD f (q - 1) with Some d, Some Dz => Some (d + Dz)%Z | _, _ => None end
  end.
Fixpoint geoT (q : nat) : N :=
  match q with
  | O | S O => 0%N
  | S q' => (N.shiftl 1 (N.of_nat (2 * q + 3)) + geoT q')%N
  end.
Definition geoN (q : nat) : N := if Nat.ltb q 2 then 0%N else ((N.shiftl 1 (N.of_nat (2 * q + 5)) - 128) / 3)%N.
Lemma geoT_3 q : (2 <= q)%nat -> (3 * geoT q + 128 = N.shiftl 1 (N.of_nat (2 * q + 5)))%N.
Proof.
  induction q as [|q IH]; intro Hq; [lia|]. destruct q as [|q]; [lia|].
  destruct q as [|q].
  - reflexivity.
  - change (geoT (S (S (S q)))) with (N.shiftl 1 (N.of_nat (2 * S (S (S q)) + 3)) + geoT (S (S q)))%N.
    rewrite N.mul_add_distr_l. specialize (IH ltac:(lia)). rewrite <- N.add_assoc, IH, !N.shiftl_1_l.
    replace (N.of_nat (2 * S (S (S q)) + 5)) with (2 + N.of_nat (2 * S (S (S q)) + 3))%N by lia.
    replace (N.of_nat (2 * S (S q) + 5)) with (N.of_nat (2 * S (S (S q)) + 3)) by lia.
    rewrite N.pow_add_r. lia.
Qed.
Theorem geoN_eq q : geoN q = geoT q.
Proof.
  unfold geoN. destruct (Nat.ltb_spec q 2) as [Hq|Hq].
  - destruct q as [|[|q]]; [reflexivity|reflexivity|lia].
  - rewrite <- (geoT_3 q Hq). replace (3 * geoT q + 128 - 128)%N with (geoT q * 3)%N by lia.
    apply N.div_mul. lia.
Qed.
Lemma geoT_S q : (2 <= q)%nat -> geoT q = (N.shiftl 1 (N.of_nat (2 * q + 3)) + geoT (q - 1))%N.
Proof. intro Hq. destruct q as [|[|q]]; [lia|lia|]. cbn [geoT]. replace (S (S q) - 1)%nat with (S q) by lia. reflexivity. Qed.
Definition tailOK (T : tailT) : bool := (tail_eqb T tE || tail_eqb T t1)%bool.
Definition fresh (q : nat) : N := (2 * lin3e0_fastphi.LpF q - 2)%N.
Lemma flevelB10_fresh q T p : tailOK T = true -> lin3s9_fresh.findp 64 1 q = Some p ->
  flevelB10 q T (fresh q) = Some (lin3s9_fresh.freshB q p).
Proof.
  intros HT Hp. unfold flevelB10, tailOK in *. rewrite HT, Hp. unfold fresh. rewrite N.eqb_refl. reflexivity.
Qed.
Lemma geoT_small q : (q < 2)%nat -> geoT q = 0%N.
Proof. intro H. destruct q as [|[|q]]; [reflexivity|reflexivity|lia]. Qed.
Lemma lvlD_spec q d : lvlD q = Some d -> exists p, lin3s9_fresh.findp 64 1 q = Some p /\ d = dB q p /\
  Z.of_N (lin3s9_fresh.freshB q p) = (2 ^ Z.of_nat (2 * q + 3) + d)%Z /\ (0 < 2 ^ Z.of_nat (2 * q + 3) + d)%Z.
Proof.
  unfold lvlD. destruct (lin3s9_fresh.findp 64 1 q) as [p|] eqn:Ep; [|discriminate].
  destruct (N.ltb_spec (N.log2 (fbB q p + 6)) (N.of_nat (2 * q + 3))) as [Hl|]; [|discriminate].
  intro H. injection H as <-. exists p. destruct (freshB_split q p Hl) as [E1 E2]. auto.
Qed.
Lemma geoT_Sz q : (2 <= q)%nat -> Z.of_N (geoT q) = (2 ^ Z.of_nat (2 * q + 3) + Z.of_N (geoT (q - 1)))%Z.
Proof. intro Hq. rewrite (geoT_S q Hq), N2Z.inj_add, N.shiftl_1_l, N2Z.inj_pow, nat_N_Z. reflexivity. Qed.
Theorem freshD_pos f : forall q Dz, freshD f q = Some Dz -> (0 <= Z.of_N (geoT q) + Dz)%Z.
Proof.
  induction f as [|f IH]; intros q Dz H; cbn [freshD] in H;
    (destruct (Nat.ltb_spec q 2) as [Hq|Hq]; [injection H as <-; rewrite geoT_small by exact Hq; lia|]); [discriminate|].
  destruct (lvlD q) as [d|] eqn:E1; [|discriminate]. destruct (freshD f (q - 1)) as [Dz'|] eqn:E2; [|discriminate].
  injection H as <-. destruct (lvlD_spec _ _ E1) as (p & _ & _ & _ & Hp). specialize (IH _ _ E2).
  rewrite (geoT_Sz q Hq). lia.
Qed.
Lemma freshD_small f q : (q < 2)%nat -> freshD f q = Some 0%Z.
Proof. intro H. destruct f; cbn [freshD]; replace (Nat.ltb q 2) with true by (symmetry; apply Nat.ltb_lt; exact H); reflexivity. Qed.
Theorem fresh_run f : forall q T G0 A Dz, tailOK T = true -> (2 <= q)%nat -> (q - 1 <= f)%nat ->
  freshD f q = Some Dz -> (A + Z.to_N (Z.of_N (geoT q) + Dz) <= G0)%N ->
  fdescS f q T (fresh q) 2 G0 A = (1%nat, fresh 1, 2%N, (A + Z.to_N (Z.of_N (geoT q) + Dz))%N).
Proof.
  induction f as [|f IH]; intros q T G0 A Dz HT Hq Hf HD HG; [lia|].
  cbn [freshD] in HD. replace (Nat.ltb q 2) with false in HD by (symmetry; apply Nat.ltb_ge; lia).
  destruct (lvlD q) as [d|] eqn:E1; [|discriminate]. destruct (freshD f (q - 1)) as [Dz'|] eqn:E2; [|discriminate].
  injection HD as <-. destruct (lvlD_spec _ _ E1) as (p & Ep & _ & Eb & Hb).
  pose proof (freshD_pos _ _ _ E2) as HR.
  set (b := lin3s9_fresh.freshB q p) in *.
  assert (ET : Z.to_N (Z.of_N (geoT q) + (d + Dz')) = (b + Z.to_N (Z.of_N (geoT (q - 1)) + Dz'))%N).
  { rewrite (geoT_Sz q Hq). lia. }
  rewrite ET in HG |- *.
  cbn [fdescS]. replace (Nat.leb 2 q) with true by (symmetry; apply Nat.leb_le; lia).
  rewrite (flevelB10_fresh q T p HT Ep). fold b.
  replace (A + b <=? G0)%N with true by (symmetry; apply N.leb_le; lia).
  change (2 * lin3e0_fastphi.LpF (q - 1) - 2)%N with (fresh (q - 1)).
  destruct (Nat.ltb_spec (q - 1) 2) as [Hq1|Hq1].
  - replace Dz' with 0%Z in * by (rewrite (freshD_small f (q - 1) Hq1) in E2; congruence).
    rewrite (geoT_small (q - 1)) by exact Hq1. change (Z.to_N (Z.of_N 0 + 0)) with 0%N. rewrite N.add_0_r.
    replace (q - 1)%nat with 1%nat by lia.
    destruct f as [|f]; reflexivity.
  - rewrite (IH (q - 1) T G0 (A + b)%N Dz' HT Hq1 ltac:(lia) E2 ltac:(lia)). rewrite N.add_assoc. reflexivity.
Qed.
Definition fastRest (f q : nat) (T : tailT) (G0 A : N) : option (nat * N * N * N) :=
  if (Nat.leb 2 q && Nat.leb (q - 1) f && tailOK T)%bool then
    match freshD f q with
    | Some Dz =>
      let tot := (A + Z.to_N (Z.of_N (geoN q) + Dz))%N in
      if (tot <=? G0)%N then Some (1%nat, fresh 1, 2%N, tot) else None
    | None => None
    end
  else None.
Theorem fastRest_spec f q T G0 A r : fastRest f q T G0 A = Some r -> fdescS f q T (fresh q) 2 G0 A = r.
Proof.
  unfold fastRest. destruct (Nat.leb_spec 2 q); [|discriminate]. destruct (Nat.leb_spec (q - 1) f); [|discriminate].
  destruct (tailOK T) eqn:HT; [|discriminate]. cbn [andb].
  destruct (freshD f q) as [Dz|] eqn:ED; [|discriminate]. rewrite geoN_eq.
  destruct (N.leb_spec (A + Z.to_N (Z.of_N (geoT q) + Dz)) G0) as [HG|]; [|discriminate].
  intro Hr. injection Hr as <-. apply fresh_run; assumption.
Qed.
Definition fdescF (fuel q : nat) (T : tailT) (s n G0 A : N) : nat * N * N * N :=
  match fuel with
  | O => (q, s, n, A)
  | S f =>
    if Nat.leb 2 q then
      match flevelB10 q T s with
      | Some b => if (A + b <=? G0)%N then
                    match fastRest f (q - 1) T G0 (A + b)%N with
                    | Some r => r
                    | None => fdescS f (q - 1) T (fresh (q - 1)) 2%N G0 (A + b)%N
                    end
                  else (q, s, n, A)
      | None => (q, s, n, A)
      end
    else (q, s, n, A)
  end.
Theorem fdescF_eq fuel q T s n G0 A : fdescF fuel q T s n G0 A = fdescS fuel q T s n G0 A.
Proof.
  destruct fuel as [|f]; [reflexivity|]. cbn [fdescF fdescS].
  destruct (Nat.leb 2 q); [|reflexivity]. destruct (flevelB10 q T s) as [b|]; [|reflexivity].
  destruct (A + b <=? G0)%N; [|reflexivity].
  destruct (fastRest f (q - 1) T G0 (A + b)%N) as [r|] eqn:E; [|reflexivity].
  symmetry. exact (fastRest_spec _ _ _ _ _ _ E).
Qed.
Definition fdesc_outF (v : lmv) (G : N) (Rt : option (list run)) : option (rcfg * list litem) :=
  match vdec v with
  | Some (FO q Tq, s) =>
    if ((2 <=? q)%nat && (s <=? 2 * lin3e0_fastphi.LpF q)%N && list_nat_eqb (vDg v) (fst (phiv (vphi v) (FO q Tq) s)))%bool then
      match fdescF q q (vT v) s (vn v) G 0%N with
      | (q', s', n', A') =>
        if Nat.leb (q' + 3) q then
          Some (lm_out (lin3s3_ret.stackN (toksN (S q') 1)) n' (enc (phiONC q' s')) (vT v)
                  (match Rt with Some Rr => pushn S0 (G - A')%N Rr | None => [] end),
                [LTok (S (S q')) (q - 2 - q'); LRuns (lin3s3_ret.stackN [2%N; lin3s9_tok.tokT q s (vn v)] ++ vL0 v)])
        else None
      end
    else None
  | _ => None
  end.
Lemma fdesc_outF_eq v G Rt : fdesc_outF v G Rt = fdesc_outS v G Rt.
Proof.
  unfold fdesc_outF, fdesc_outS. destruct (vdec v) as [[[P T'|q Tq|P|P] s]|]; try reflexivity. rewrite fdescF_eq. reflexivity.
Qed.
Definition try_fdescF (v : lmv) (c : rcfg) : option (rcfg * list litem) :=
  if (tail_eqb (vT v) tE || tail_eqb (vT v) t1)%bool then
  match vR v with
  | (S0, G) :: Rt => fdesc_outF v G (Some Rt)
  | [] => fdesc_outF v (N.shiftl 1 (N.of_nat (2 * length (vDg v) + 8))) None
  | _ => None
  end
  else None.
Theorem try_fdescF_eq v c : try_fdescF v c = try_fdescS v c.
Proof.
  unfold try_fdescF, try_fdescS. destruct (_ || _)%bool; [|reflexivity].
  destruct (vR v) as [|[[] G] Rt]; rewrite ?fdesc_outF_eq; reflexivity.
Qed.
