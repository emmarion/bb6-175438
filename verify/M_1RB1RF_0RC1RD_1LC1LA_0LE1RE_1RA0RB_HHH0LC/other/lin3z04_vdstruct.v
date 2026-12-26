From BusyCoq Require BB62.
From L3 Require lin3c1_cfast2 lin3e0_fastphi lin3e1b_fastphi2 lin3s13_vfresh lin3s14_fdesc lin3s9_fresh lin3z04_fdh.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s3_ret lin3s11_tape lin3s14_ltape lin3s14_lmove lin3s5_vdesc lin3c4_cvd lin3e47_frame lin3z04_vdsum lin3z04_vd2.
From Coq Require Import List Arith NArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma tok_LpF q : 6 * lin3e0_fastphi.LpF q + 2 = tok q.
Proof. rewrite tok_eq, lin3e0_fastphi.LpF_eq. reflexivity. Qed.
Lemma vall_toks q : forall L P M acc L' P' M' acc', (1 <= q)%nat -> vall q L (tok q) P M acc = Some (L', P', M', acc') ->
  acc' = toksN 2 (q - 1) ++ acc.
Proof.
  induction q as [|q IH]; intros L P M acc L' P' M' acc' Hq H; [lia|]. destruct q as [|q].
  - cbn [vall] in H. injection H as _ _ _ <-. reflexivity.
  - rewrite vall_S in H by lia. destruct (lin3s9_fresh.findp 64 1 (S (S q))) as [p|]; [|discriminate].
    destruct (_ <=? _); [|discriminate]. rewrite <- (tok_dbl (S q)), !N.div2_double in H.
    apply IH in H; [|lia]. subst acc'. rewrite tok_dbl. replace (S (S q) - 1)%nat with ((S q - 1) + 1)%nat by lia.
    rewrite toksN_add, <- app_assoc. replace (2 + (S q - 1))%nat with (S (S q)) by lia. reflexivity.
Qed.
Definition vdrop (q : nat) (s G : N) : option (N * N) :=
  match lin3s13_vfresh.vflevelBF q s with
  | Some b =>
    let q1 := (q - 1)%nat in let L := lin3e0_fastphi.LpF q1 in let tk := 6 * L + 2 in
    match vallN q1 (N.of_nat q1) L tk 0 0 [] with
    | Some (L', P, M, _) => let S0 := geo tk + P in let E := b + (S0 - M) in
      if M <=? S0 then if E <=? G then Some (2 * L' - 2, E) else None else None
    | None => None
    end
  | None => None
  end.
Lemma vall_acc q : forall L tk P M acc acc2 L' P' M' r, vall q L tk P M acc = Some (L', P', M', r) -> exists r2, vall q L tk P M acc2 = Some (L', P', M', r2).
Proof.
  induction q as [|q IH]; intros L tk P M acc acc2 L' P' M' r H; [cbn in *; injection H as <- <- <- _; eexists; reflexivity|].
  destruct q as [|q]; [cbn in *; injection H as <- <- <- _; eexists; reflexivity|].
  rewrite vall_S in H |- * by lia. destruct (lin3s9_fresh.findp 64 1 (S (S q))); [|discriminate]. destruct (_ <=? _); [|discriminate].
  exact (IH _ _ _ _ _ _ _ _ _ _ H).
Qed.
Lemma vdrop_ok q s n G s' E : (3 <= q)%nat -> vdrop q s G = Some (s', E) ->
  lin3c4_cvd.vdescT q q s n G 0 [] = (1%nat, s', 2, E, toksN 2 (q - 2) ++ [2; 6 + 3 * s + n]).
Proof.
  intros Hq H. unfold vdrop in H. destruct (lin3s13_vfresh.vflevelBF q s) as [b|] eqn:Eb; [|discriminate]. cbv zeta in H.
  rewrite vallN_eq in H. remember (6 * lin3e0_fastphi.LpF (q - 1) + 2) as tk eqn:Etk.
  destruct (vall _ _ _ _ _ _) as [[[[L' P] M] r]|] eqn:Ev; [|discriminate].
  remember (geo tk + P - M) as B0 eqn:EB0.
  destruct (N.leb_spec M (geo tk + P)) as [H1|]; [|discriminate].
  destruct (N.leb_spec (b + B0) G) as [H2|]; [|discriminate]. injection H as <- <-.
  apply (vall_acc _ _ _ _ _ _ [2; 6 + 3 * s + n]) in Ev as [r2 Ev].
  assert (HT := Ev). rewrite Etk, tok_LpF in HT. apply vall_toks in HT; [|lia].
  assert (H3 : (1 <= q - 1)%nat) by lia. destruct (vall_spec _ _ _ _ _ _ _ _ _ _ H3 Ev) as (B & HB & HF).
  assert (EB : B0 = B) by (rewrite EB0, Etk, (geo_eq _ H3), <- Etk; clear - HB; lia). clear EB0. subst B0.
  assert (Hf : exists f, q = S f) by (exists (q - 1)%nat; lia). destruct Hf as [f Ef].
  rewrite Ef at 1. cbn [lin3c4_cvd.vdescT]. replace (Nat.leb 2 q) with true by (symmetry; apply Nat.leb_le; lia). rewrite Eb.
  rewrite N.add_0_l. replace (b <=? G) with true by (symmetry; apply N.leb_le; lia). cbv zeta. rewrite <- Etk.
  rewrite HF by lia. rewrite HT. replace (q - 1 - 1)%nat with (q - 2)%nat by lia. reflexivity.
Qed.
Definition vdesc_outS (n : N) (L0 : list run) (Dg : list nat) (T : tailT) (G : N) (Rr : list run) : option (rcfg * list litem) :=
  match decodeW Dg T with
  | Some (FVO q, s) =>
    if (Nat.leb 5 q && N.leb s (2 * LpN q) && list_nat_eqb Dg (fst (lin3e1b_fastphi2.phiVONW2 q s)) &&
        tail_eqb T (snd (lin3e1b_fastphi2.phiVONW2 q s)))%bool then
      match vdrop q s G with
      | Some (s', e) => Some (lm_out (stackN (toksN 2 1)) 2 (XVF 1 s') (TVF 1 s') (pushn S0 (G - e) Rr),
                              [LTok 3 (q - 3); LRuns (stackN [2; 6 + 3 * s + n] ++ L0)])
      | None => None
      end
    else None
  | _ => None
  end.
Lemma vdesc_outS_ok n L0 Dg T G Rr c ZL : vdesc_outS n L0 Dg T G Rr = Some (c, ZL) ->
  vdesc_outT n L0 Dg T G (Some Rr) = Some (appL c (matL ZL), 0).
Proof.
  unfold vdesc_outS, vdesc_outT. destruct (decodeW Dg T) as [[[q Tq|q Tq|q|q] s]|]; try discriminate.
  destruct (_ && _)%bool eqn:Eb; [|discriminate]. do 3 apply andb_prop in Eb as [Eb ?]. apply Nat.leb_le in Eb.
  replace (Nat.leb 2 q) with true by (symmetry; apply Nat.leb_le; lia). rewrite H1, H0, H. cbn [andb].
  destruct (vdrop q s G) as [[s' e]|] eqn:Ed; [|discriminate]. intro HH. injection HH as <- <-.
  rewrite (vdrop_ok q s n G s' e ltac:(lia) Ed). replace (Nat.ltb 1 q) with true by (symmetry; apply Nat.ltb_lt; lia).
  rewrite lin3s14_fdesc.lm_out_appL. do 3 f_equal. cbn [matL]. rewrite app_nil_r.
  replace (q - 2)%nat with (1 + (q - 3))%nat by lia. rewrite toksN_add, !stackN_app, <- !app_assoc. reflexivity.
Qed.
Definition vd3S (x : lscfg) : option (lscfg * N) :=
  match x with
  | (((C, LL, S1, RR), Z), []) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some ((S0, G) :: r :: Rt) =>
          match vdesc_outS n L0 Dg T G (r :: Rt) with Some (c, ZL) => Some (((c, Z), ZL), 0) | None => None end
        | _ => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma vd3S_vd2S x y k : vd3S x = Some (y, k) -> exists y2, vd2S x = Some (y2, k) /\ sdenL y2 = sdenL y.
Proof.
  destruct x as [[[[[q LL] s] RR] Z] ZL]. destruct q, s; cbn [vd3S vd2S]; try discriminate; destruct ZL; try discriminate.
  destruct (left_split LL) as [[n L0]|]; [|discriminate]. destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (strip _ RR) as [[|[[] G] [|r Rt]]|]; try discriminate.
  destruct (vdesc_outS n L0 Dg T G (r :: Rt)) as [[c ZL]|] eqn:Eo; [|discriminate]. intro H. injection H as <- <-.
  apply vdesc_outS_ok in Eo. rewrite vdesc_outF_eq, Eo. eexists. split; [reflexivity|]. rewrite sdenL_nil. reflexivity.
Qed.
Theorem vd3S_sound : LSound vd3S.
Proof. intros x y k H. destruct (vd3S_vd2S _ _ _ H) as (y2 & Ey & D). rewrite <- D. exact (vd2S_sound _ _ _ Ey). Qed.
From L3 Require Import lin3b2_shift lin3s14_fb lin3s14_rmac2 lin3s15_lift.
Definition bigBlk (s : Sym) (RR : list run) : bool :=
  match RR with
  | (b, n) :: t => if sym_eqb b s then ((64 <=? n) || match t with (_, m) :: _ => 64 <? m | [] => false end)%bool else 64 <? n
  | [] => false
  end.
Definition fb2L (c : rcfg) : option (rcfg * N) :=
  let '(q, LL, s, RR) := c in
  if bigBlk s RR then if is_wc c then fb2 c else if (hasNZ LL && rlen 2 RR && hasNZ RR)%bool then macro c else None
  else fb2 c.
Theorem fb2L_sound c c' k X Y : fb2L c = Some (c', k) -> LB (denote (appR (appL c X) Y)) (denote (appR (appL c' X) Y)) k.
Proof.
  destruct c as [[[q LL] s] RR]. unfold fb2L. destruct (bigBlk s RR); [|apply fb2_sound].
  destruct (is_wc _); [apply fb2_sound|]. destruct (hasNZ LL && rlen 2 RR && hasNZ RR)%bool eqn:HG; [|discriminate].
  apply andb_prop in HG as [HG HNR]. apply andb_prop in HG as [HNL _].
  intro Em. exists (N.to_nat k). split; [lia|]. apply macro_sound. cbn [appL appR].
  rewrite (macro_appR q (LL ++ X) s RR Y HNR), (macro_appL _ _ _ _ X _ _ HNL Em). reflexivity.
Qed.
Definition fb2S (x : lscfg) : option (lscfg * N) :=
  match x with ((c, Z), ZL) => match fb2L c with Some (c', k) => Some (((c', Z), ZL), k) | None => None end end.
Theorem fb2S_sound : LSound fb2S.
Proof.
  intros [[c Z] ZL] [[c' Z'] ZL'] k. cbn [fb2S]. destruct (fb2L c) as [[c1 k1]|] eqn:Eo; [|discriminate].
  intro H. injection H as <- <- <- <-. cbn [sdenL]. unfold sden. exact (fb2L_sound _ _ _ _ _ Eo).
Qed.
Definition lift0 (m : rcfg -> option (rcfg * N)) (x : lscfg) : option (lscfg * N) :=
  match x with ((c, []), []) => match m c with Some (c', k) => Some (((c', []), []), k) | None => None end | _ => None end.
Lemma lift0_sound m : (forall c c' k, m c = Some (c', k) -> LB (denote c) (denote c') k) -> LSound (lift0 m).
Proof.
  intros Hm [[c Z] ZL] [[c' Z'] ZL'] k. destruct Z; [|discriminate]. destruct ZL; [|discriminate]. cbn [lift0].
  destruct (m c) as [[c1 k1]|] eqn:Eo; [|discriminate]. intro H. injection H as <- <- <- <-. rewrite !sdenL_nil, !sden_nil. exact (Hm _ _ _ Eo).
Qed.
Definition entF (j : N) : lsmac := if j =? 324 then fo vd3S else if j =? 325 then fo fb2S else if j =? 4 then fo (lift0 lin3c1_cfast2.try_bcovf2) else if j =? 300 then lin3z04_fdh.e300H else entE j.
Lemma entF_sound j : LSound (entF j).
Proof.
  unfold entF. destruct (j =? 324); [exact (fo_sound _ vd3S_sound)|]. destruct (j =? 325); [exact (fo_sound _ fb2S_sound)|].
  destruct (j =? 4); [exact (fo_sound _ (lift0_sound _ lin3c1_cfast2.try_bcovf2_sound))|].
  destruct (j =? 300); [exact lin3z04_fdh.e300H_sound|apply entE_sound].
Qed.
