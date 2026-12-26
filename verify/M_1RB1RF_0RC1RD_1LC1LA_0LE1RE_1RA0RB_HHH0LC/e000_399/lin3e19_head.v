From L3 Require lin3c9_glue lin3d23_casc lin3d31_child lin3s_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e17_word.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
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
