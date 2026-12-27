(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_r6_sym c0_to_c0_closure c2_to_c9_glue c6_to_m1_ucert d31_to_e16_pi d40_to_r20_jumpc e17_to_e19_step s_collision_to_shed.
From L3 Require lin3e16_child.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e19_head.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e17_word.
Lemma psweep_01 D : forall L, Forall (fun x => x <= 1) D -> lin3s_frame.psweep L (enc D) = Some (stk D ++ L).
Proof.
  induction D as [|d D IH] using rev_ind; intros L H; [reflexivity|].
  apply Forall_app in H as [HD Hd]. inversion Hd as [|? ? Hd1 _]; subst.
  rewrite enc_app, stk_snoc. revert L. clear IH Hd.
  induction D as [|e D IH]; intro L.
  - cbn [enc app]. destruct d as [|[|d]]; [reflexivity|reflexivity|lia].
  - inversion HD as [|? ? He HD']; subst. cbn [enc app]. unfold stk in *. cbn [map rev].
    destruct e as [|[|e]]; [| |lia]; cbn [dt repeat app lin3s_frame.psweep]; rewrite (IH HD'), <- !app_assoc; reflexivity.
Qed.
Lemma walk_wfold K : forall W Y, walk K W = Some Y -> lin3d23_casc.wfold K W = Y.
Proof.
  induction K as [|t K IH]; intros W Y H; cbn [walk] in H.
  - injection H as <-. reflexivity.
  - destruct ((2 <=? t) && nz W)%bool; [|discriminate]. exact (IH _ _ H).
Qed.
Lemma stk_ge2 D : Forall (le 2) (stk D).
Proof. unfold stk. apply Forall_rev. apply Forall_forall. intros x Hx. apply in_map_iff in Hx as (y & <- & _). lia. Qed.
Lemma dg_le1 w : NF w -> Forall (fun x => x <= 1) (dg w).
Proof.
  induction 1 as [|x w Hx _ IH]; [constructor|]. cbn [dg].
  destruct x; cbn in Hx; try discriminate; cbn [pdig app]; repeat constructor; try lia; exact IH.
Qed.
Lemma resume0 w s K : NF w -> lin3s_frame.psweep [3] (enc (dg w ++ [0])) = Some (2 :: s :: K) ->
  Forall (le 2) (s :: K) /\
  lin3d23_casc.wfold (lin3c9_glue.c7toks (lin3d31_child.keyE 0) s ++ K) [Tp] = enc (2 :: dg w ++ [0; 0]).
Proof.
  intros Hn H.
  rewrite psweep_01 in H by (apply Forall_app; split; [apply dg_le1; exact Hn | repeat constructor]).
  rewrite stk_snoc in H. cbn [Nat.add app] in H. injection H as E.
  split.
  { rewrite <- E. apply Forall_app. split; [apply stk_ge2 | repeat constructor]. }
  cbn [lin3d31_child.keyE lin3c9_glue.c7toks app].
  assert (ES : 2 :: 2 :: s :: K = stk (1 :: dg w ++ [0; 0])).
  { unfold stk in *. cbn [map rev]. rewrite map_app, rev_app_distr. cbn [map rev app Nat.add].
    rewrite E. reflexivity. }
  rewrite ES.
  pose proof (walk_stk (1 :: dg w ++ [0; 0]) [Tp] ltac:(discriminate) eq_refl) as W.
  rewrite (walk_wfold _ _ _ W). cbn [inc_head tl0]. rewrite app_nil_r. reflexivity.
Qed.
Definition mk (b a : nat) : ps := match b, a with O, O => pC | O, _ => pD | _, O => pA | _, _ => pB end.
Fixpoint rpf (f : nat -> ps) (b : nat) (v : list ps) : list ps :=
  match v with [] => [f b] | y :: v' => mk b (phi_ y) :: rpf f (plo y) v' end.
Fixpoint rpu (b : nat) (v : list ps) : list ps :=
  match v with [] => [] | y :: v' => mk b (phi_ y) :: rpu (plo y) v' end.
Fixpoint lastb (b : nat) (v : list ps) : nat := match v with [] => b | y :: v' => lastb (plo y) v' end.
Definition f0 (b : nat) : ps := mk b 0.
Definition fK (b : nat) : ps := match b with O => pC | _ => pB end.
Lemma rpf_split f v : forall b, rpf f b v = rpu b v ++ [f (lastb b v)].
Proof. induction v as [|y v IH]; intro b; [reflexivity|]. cbn [rpf rpu lastb app]. rewrite IH. reflexivity. Qed.
Lemma rpu_length v : forall b, length (rpu b v) = length v.
Proof. induction v as [|y v IH]; intro b; [reflexivity|]. cbn [rpu length]. rewrite IH. reflexivity. Qed.
Lemma rpf_length f v b : length (rpf f b v) = S (length v).
Proof. rewrite rpf_split, length_app, rpu_length. cbn. lia. Qed.
Lemma mk_nfz b a : nfz (mk b a) = true.
Proof. destruct b, a; reflexivity. Qed.
Lemma NF_rpu v : forall b, NF (rpu b v).
Proof. induction v as [|y v IH]; intro b; [constructor|]. cbn [rpu]. constructor; [apply mk_nfz | apply IH]. Qed.
Lemma lastb_le1 v : forall b, NF v -> b <= 1 -> lastb b v <= 1.
Proof.
  induction v as [|y v IH]; intros b Hn Hb; [exact Hb|]. inversion Hn as [|? ? Hy Hv]; subst. cbn [lastb].
  apply IH; [exact Hv|]. destruct y; cbn in Hy; try discriminate; cbn; lia.
Qed.
Lemma plo_le1 y : nfz y = true -> plo y <= 1.
Proof. destruct y; cbn; intro H; try discriminate; lia. Qed.
Lemma pdig_mk b a : b <= 1 -> a <= 1 -> pdig (mk b a) = [b; a].
Proof. intros Hb Ha. destruct b as [|[|b]], a as [|[|a]]; try lia; reflexivity. Qed.
Lemma phi_le1 y : phi_ y <= 1.
Proof. destruct y; cbn; lia. Qed.
Lemma dg_rp v : forall b, NF v -> b <= 1 -> dg (rpf f0 b v) = b :: dg v ++ [0].
Proof.
  induction v as [|y v IH]; intros b Hn Hb.
  - cbn [rpf dg]. unfold f0. rewrite pdig_mk by lia. reflexivity.
  - inversion Hn as [|? ? Hy Hv]; subst. cbn [rpf dg].
    rewrite pdig_mk by (try exact Hb; apply phi_le1). rewrite (IH _ Hv (plo_le1 y Hy)), pdig_hl. reflexivity.
Qed.
Local Open Scope N_scope.
Lemma tdg_mk b a : (b <= 1)%nat -> (a <= 1)%nat -> tdg (mk b a) + N.of_nat a = 2 * N.of_nat b + 1.
Proof. intros Hb Ha. destruct b as [|[|b]], a as [|[|a]]; try lia; reflexivity. Qed.
Lemma tdg_pl y : nfz y = true -> tdg y + N.of_nat (plo y) = 2 * N.of_nat (phi_ y) + 1.
Proof. destruct y; cbn; intro H; try discriminate; reflexivity. Qed.
Theorem Tv_rp v : forall b, NF v -> (b <= 1)%nat ->
  Tv (rpf f0 b v) + 2 * Tv v + 4 = (2 * N.of_nat b + 2) * 4 ^ N.of_nat (S (length v)).
Proof.
  induction v as [|y v IH]; intros b Hn Hb.
  - destruct b as [|[|b]]; [reflexivity|reflexivity|lia].
  - inversion Hn as [|? ? Hy Hv]; subst. cbn [rpf Tv]. rewrite rpf_length. cbn [length].
    pose proof (IH _ Hv (plo_le1 y Hy)) as E. pose proof (tdg_mk b (phi_ y) Hb (phi_le1 y)) as E1.
    pose proof (tdg_pl y Hy) as E2. rewrite (pow4_S (S (length v))).
    set (q := 4 ^ N.of_nat (S (length v))) in *. nia.
Qed.
Lemma Tv_fK v b : (b <= 1)%nat -> NF v -> Tv (rpf fK b v) + 4 * N.of_nat (lastb b v) = Tv (rpf f0 b v).
Proof.
  intros Hb Hn. rewrite !rpf_split, !Tv_app. cbn [length Tv].
  pose proof (lastb_le1 v b Hn Hb) as H. destruct (lastb b v) as [|[|k]]; [| |lia]; cbn; lia.
Qed.
Lemma NF_fK v b : NF (rpf fK b v).
Proof. rewrite rpf_split. apply NF_app. split; [apply NF_rpu|]. constructor; [destruct (lastb b v); reflexivity|constructor]. Qed.
Local Close Scope N_scope.
Theorem head_round x v : NF (x :: v) ->
  let W0 := rpf fK (plo x) v in let k := lastb (plo x) v in
  enc (2 :: dg (x :: v) ++ [0; 0]) = enc ((2 :: [phi_ x]) ++ dg (rpf f0 (plo x) v) ++ [0]) /\
  iterC k (enc (2 :: dg (x :: v) ++ [0; 0])) tE = Some (enc ((2 :: [phi_ x]) ++ dg W0 ++ [0]), tE, (4 * k)%nat) /\
  (k <= 1)%nat.
Proof.
  intro Hn. inversion Hn as [|? ? Hx Hv]; subst. cbv zeta.
  pose proof (lastb_le1 v (plo x) Hv (plo_le1 x Hx)) as Hk.
  assert (E0 : (2 :: dg (x :: v) ++ [0; 0])%nat = ((2 :: [phi_ x]) ++ dg (rpf f0 (plo x) v) ++ [0])%nat).
  { rewrite (dg_rp v _ Hv (plo_le1 x Hx)). cbn [dg]. rewrite pdig_hl. cbn [app]. rewrite <- !app_assoc. reflexivity. }
  split; [rewrite E0; reflexivity|]. split; [|exact Hk].
  rewrite E0. rewrite !rpf_split.
  destruct (lastb (plo x) v) as [|[|k]]; [| |lia].
  - cbn [iterC f0 fK mk]. reflexivity.
  - cbn [iterC f0 fK mk].
    pose proof (bridge [phi_ x] (rpu (plo x) v ++ [pA]) tE ltac:(constructor; [apply phi_le1|constructor])
                  (or_introl eq_refl)) as B.
    assert (R : rnd (rpu (plo x) v ++ [pA]) = (rpu (plo x) v ++ [pB], false, true)).
    { unfold rnd. apply (rndc_NF_nc _ (NF_rpu v _)). reflexivity. }
    rewrite R in B. cbn [addLast] in B. cbn [app] in B |- *. rewrite B. reflexivity.
Qed.
Lemma valW_NF_pos w : NF w -> w <> [] -> (1 <= valW w)%N.
Proof.
  intros H Hne. destruct w as [|x w]; [congruence|]. inversion H as [|? ? Hx _]; subst. cbn [valW].
  destruct x; cbn in Hx; try discriminate; cbn [offp]; lia.
Qed.
End lin3e19_head.

Module lin3e19_chain.
Import Individual62 ES_v3 lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3d31_child lin3m3_child lin3r13_psi lin3s7_blk lin3s7_cells
 lin3r20_jumpc lin3e0_fastphi lin3e16_child lin3e19_land lin3e19_head lin3e19_step List Arith Lia NArith ZArith Bool ListNotations.
Local Open Scope N_scope.
Fixpoint ChOK (P : nat) (h : N) (wb : list ps) (G : N) (Hs : list N) : Prop :=
  match Hs with
  | H :: Hs' => exists h' w', NF w' /\ okW w' /\ length w' = P /\ (h' = 0 \/ h' = 1) /\ 3 <= G /\
        Tv w' + hvO P h' + G + 4 * nfrz wb = Tv wb + hvO P h + 2 /\ ChOK (S P) h' (w' ++ [pDp]) H Hs'
  | [] => G = 6 /\ exists u, NF u /\ wb = u ++ [pB; pD; pDp]
  end.
Theorem chain_exS Hs : forall P h wb s G, OSt P h wb s -> ChOK P h wb G Hs ->
  exists cs fin sf hf u, chainb P s G Hs cs fin = Some ((P + length Hs + 2)%nat, sf, 4%nat) /\
                    sf <= 2 * LpN (P + length Hs + 2) /\ NF u /\
                    OSt (P + length Hs + 2) hf (u ++ [pC; pA; pC; pA; pDp]) sf.
Proof.
  induction Hs as [|H Hs IH]; intros P h wb s G HS HC.
  - destruct HC as (-> & u & Hu & ->).
    destruct (finalb_ex P s h u HS Hu) as [F HSf].
    destruct (OSt_facts _ _ _ _ HSf) as (Hsf & _).
    exists (@nil step), (1, 2%nat, 3%nat, S (S P), valW (u ++ [pC; pA; pC; pA; pDp]) + offO (S (S P)) h),
      (valW (u ++ [pC; pA; pC; pA; pDp]) + offO (S (S P)) h), h, u.
    cbn [length chainb]. replace (P + 0 + 2)%nat with (S (S P)) by lia.
    split; [exact F|]. split; [exact Hsf|]. split; [exact Hu | exact HSf].
  - destruct HC as (h' & w' & Hn & Hok & Hl & Hh & HG & E & HC').
    destruct (stepb_ex P s h wb G H h' w' HS Hn Hok Hl Hh HG E) as [St HS2].
    destruct (IH _ _ _ _ _ HS2 HC') as (cs & fin & sf & hf & u & Ec & Hsf & Hu & HOf).
    exists ((s - (valW w' + offO P h'), 2%nat, 0%nat, S P, valW (w' ++ [pDp]) + offO (S P) h') :: cs), fin, sf, hf, u.
    cbn [length chainb]. rewrite St.
    replace (P + S (length Hs) + 2)%nat with (S P + length Hs + 2)%nat by lia.
    split; [exact Ec|]. split; [exact Hsf|]. split; [exact Hu | exact HOf].
Qed.
Theorem chain_ex Hs : forall P h wb s G, OSt P h wb s -> ChOK P h wb G Hs ->
  exists cs fin sf, chainb P s G Hs cs fin = Some ((P + length Hs + 2)%nat, sf, 4%nat) /\
                    sf <= 2 * LpN (P + length Hs + 2).
Proof.
  intros P h wb s G HS HC. destruct (chain_exS Hs P h wb s G HS HC) as (cs & fin & sf & _ & _ & E & L & _). exists cs, fin, sf. split; assumption.
Qed.
Lemma forallb_le2 l : Forall (le 2) l -> forallb (Nat.leb 2) l = true.
Proof. intro H. apply forallb_forall. rewrite Forall_forall in H. intros x Hx. apply Nat.leb_le. exact (H x Hx). Qed.
(* The child certificate from its parts: cert_exS below, lin3e28_step.cert_exG, lin3e31_child.cert_F2 and the three tails of lin3zg_tail are instances.  Q: what one wants to know of the final state. *)
Theorem cert_exA (Q : N -> Prop) P rho gbc c Yd (gc kr ur : nat) wJ h0 W0 s K :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> (gc <= 3)%nat -> 1 + N.of_nat gc <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  okW wJ -> fzl wJ = true -> length wJ = S P ->
  (psi (FE (S P) tE) (valW wJ) = psi (FE (S P) tE) rho - Z.of_N (gbc - N.of_nat gc))%Z ->
  lin3s_frame.psweep [3%nat] (enc (dg wJ ++ [0])%nat) = Some (2 :: s :: K)%nat -> Forall (le 2) (s :: K) ->
  iterC kr (lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE gc) s ++ K) [Tp]) tE =
     Some (enc ((2 :: [N.to_nat h0]) ++ dg W0 ++ [0])%nat, tE, ur) ->
  OSt (S P) h0 W0 (valW W0 + offO (S P) h0) ->
  N.of_nat ur <= 6 * LpN P ->
  (exists cs fin sf, chainb (S P) (valW W0 + offO (S P) h0) (6 * LpN P - N.of_nat ur) (gapsN (P - 1) ++ [6]) cs fin =
                       Some ((2 * P + 3)%nat, sf, 4%nat) /\ Q sf) ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ Q sf.
Proof.
  intros HP Hr Hgc Hg Ed EY Hok Hf Hl Epsi Eps HF Hhead HS0 Hur (cs & fin & sf & Ec & Hsf).
  assert (HE : ESt (S P) wJ (valW wJ)) by (unfold ESt; repeat split; try assumption; lia).
  destruct (ESt_facts _ _ _ HE) as (Hr' & Hphi & _).
  assert (HU : 1 <= gbc - N.of_nat gc) by lia.
  destruct (land (FE (S P) tE) rho (valW wJ) (gbc - N.of_nat gc) (or_introl eq_refl) Hr Hr' HU Epsi) as [Hle Hu].
  destruct (OSt_facts _ _ _ _ HS0) as (_ & _ & _ & _ & _ & Hphi0 & _).
  exists (rho - valW wJ, gc, kr, S P, valW W0 + offO (S P) h0, cs, fin), sf, (incOf cs fin kr (rho - valW wJ)).
  split; [|exact Hsf].
  unfold childChk.
  assert (B1 : (Nat.leb 2 P && (rho - valW wJ <=? rho) && (rho <=? LpN (S P) - 1) && Nat.leb gc 3 &&
                (usedFN (FE (S P) tE) rho (rho - valW wJ) + N.of_nat gc =? gbc))%bool = true).
  { rewrite Hu. repeat (apply andb_true_intro; split);
      [apply Nat.leb_le; (clear - HP;lia) | apply N.leb_le; (clear - HU Hr;lia) | apply N.leb_le; (clear - Hr;lia) | apply Nat.leb_le; (clear - Hgc;lia) | apply N.eqb_eq; (clear - HU;lia)]. }
  rewrite B1, Ed, EY. replace (rho - (rho - valW wJ)) with (valW wJ) by lia.
  rewrite Hphi. change (enc (2 :: dg wJ ++ [0])%nat) with (Tp :: T1 :: enc (dg wJ ++ [0])%nat).
  cbv iota beta. rewrite Eps, (forallb_le2 _ HF), Hhead, Hphi0. cbn [app]. rewrite rts_eqb_refl.
  assert (B2 : (N.of_nat ur <=? 6 * LpN P) = true) by (apply N.leb_le; exact Hur). rewrite B2. cbn [andb].
  rewrite Ec. reflexivity.
Qed.
Lemma psweep_ex w : NF w -> w <> [] -> exists s K, lin3s_frame.psweep [3%nat] (enc (dg w ++ [0])%nat) = Some (2 :: s :: K)%nat.
Proof.
  intros Hn He. rewrite psweep_01 by (apply Forall_app; split; [apply dg_le1; exact Hn | repeat constructor]).
  rewrite stk_snoc. destruct w as [|x v]; [congruence|]. cbn [dg]. rewrite pdig_hl. cbn [app].
  change (phi_ x :: plo x :: dg v) with ([phi_ x] ++ (plo x :: dg v)).
  destruct (stk ([phi_ x] ++ plo x :: dg v)) as [|s K] eqn:E.
  - unfold stk in E. rewrite map_app, rev_app_distr in E. cbn [map rev] in E.
    apply app_eq_nil in E as [_ E]. discriminate.
  - exists s, (K ++ [3%nat]). reflexivity.
Qed.
Theorem cert_exS P rho gbc c Yd x v :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 1 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  NF (x :: v) -> okW (x :: v) -> length (x :: v) = S P ->
  (psi (FE (S P) tE) (valW (x :: v)) = psi (FE (S P) tE) rho - Z.of_N gbc)%Z ->
  okW (rpf fK (plo x) v) ->
  ChOK (S P) (N.of_nat (phi_ x)) (rpf fK (plo x) v) (6 * LpN P - 4 * N.of_nat (lastb (plo x) v)) (gapsN (P - 1) ++ [6]) ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3) /\
  exists hf u, NF u /\ OSt (2 * P + 3) hf (u ++ [pC; pA; pC; pA; pDp]) sf.
Proof.
  intros HP Hr Hg Ed EY Hn Hok Hl Epsi Hok0 HC. set (h0 := N.of_nat (phi_ x)) in *.
  assert (Hh0 : h0 = 0 \/ h0 = 1) by (unfold h0; destruct x; cbn; auto).
  assert (Hl0 : length (rpf fK (plo x) v) = S P) by (rewrite rpf_length; cbn [length] in Hl; lia).
  pose proof (OSt_NF (S P) h0 _ (NF_fK v (plo x)) Hok0 Hl0 ltac:(lia) Hh0) as HS0.
  destruct (chain_exS _ _ _ _ _ _ HS0 HC) as (cs & fin & sf & hf & u & Ec & Hsf & HuN & HOf).
  rewrite length_app, gapsN_len in Ec, Hsf, HOf. cbn [length] in Ec, Hsf, HOf.
  replace (S P + (P - 1 + 1) + 2)%nat with (2 * P + 3)%nat in Ec, Hsf, HOf by (clear - HP;lia).
  destruct (head_round x v Hn) as (_ & Hit & Hk).
  destruct (psweep_ex (x :: v) Hn ltac:(discriminate)) as (s & K & Eps). destruct (resume0 (x :: v) s K Hn Eps) as [HF Ew].
  apply (cert_exA (fun sf => sf <= 2 * LpN (2 * P + 3) /\ exists hf u, NF u /\ OSt (2 * P + 3) hf (u ++ [pC; pA; pC; pA; pDp]) sf)
    P rho gbc c Yd 0 (lastb (plo x) v) (4 * lastb (plo x) v) (x :: v) h0 (rpf fK (plo x) v) s K); try assumption.
  - lia.
  - apply fzl_NF. exact Hn.
  - cbn [N.of_nat]. rewrite N.sub_0_r. exact Epsi.
  - rewrite Ew. unfold h0. rewrite Nat2N.id. exact Hit.
  - pose proof (LpN_pos P). lia.
  - exists cs, fin, sf. replace (N.of_nat (4 * lastb (plo x) v)) with (4 * N.of_nat (lastb (plo x) v)) by lia.
    split; [exact Ec|]. split; [exact Hsf|]. exists hf, u. split; assumption.
Qed.
End lin3e19_chain.
