From Coq Require Import Lia. Unset Lia Cache. Unset Nia Cache.
(* lin3z09: the phi jump (M9: 99 / 302 / 499 / 332), WALK (402) without the length of the left list, and the small window rules (404, 415, 609 .. 613, 600)
   called directly instead of through the dispatcher, for L3 = 1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s4_sim lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove lin3s14_rsim lin3s19_end lin3s20_front lin3s20_junc lin3s21_fold.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b2_fast.
From L3 Require Import lin3e0_sim7 lin3s10_lm lin3s14_rmac1 lin3s14_rmac2 lin3s14_chain lin3s14_fb.
From L3 Require Import lin3e47_frame lin3e47_fast lin3c6_fast lin3e46_kern.
From L3 Require Import lin3z09_blk.
From L3 Require Import lin3z09_reg lin3z09_h2 lin3z09_kern.
From L3 Require lin3e1b_sim8 lin3e1b_sim9 lin3e1b_fastphi2 lin3s15_lift lin3s5_absorb lin3e4_loc lin3e4_memo scout1_wlift lin3s3_ret lin3s3_walk lin3s4_ret2 lin3s2_level0 lin3w_wipe lin3e0_fastphi.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.

(* ---------- M9 ---------- *)
Fixpoint refineY (fuel : nat) (Fm : fam) (s g k c0 : N) : option (N * (list nat * tailT) * N) :=
  match fuel with
  | O => None
  | S f => if (k =? 0)%N then None else
           let u := uY Fm s k c0 in
           if (u <=? g)%N then Some (k, phiFNH2 Fm (s - k), u) else refineY f Fm s g (k - ((u - g) / 3 + 1)) c0
  end.
Lemma refineY_eq fuel : forall Fm s g k cs, refineY fuel Fm s g k (N.of_nat cs) = lin3e1b_sim8.refine8 fuel Fm s g k cs.
Proof.
  induction fuel as [|f IH]; intros Fm s g k cs; [exact eq_refl|]. cbn [refineY lin3e1b_sim8.refine8].
  destruct (k =? 0)%N; [exact eq_refl|]. cbv zeta. rewrite uY_P. unfold lin3s5_absorb.usedP. rewrite phiFNH2_eq.
  match goal with |- (if ?b then _ else _) = _ => destruct b end; [exact eq_refl|apply IH].
Qed.
Definition chooseY (Fm : fam) (s c0 : N) (R' : list run) : option (N * (list nat * tailT) * N) :=
  match avail R' with
  | None => let PS := phiFNH2 Fm 0 in Some (s, PS, (3 * s + N.of_nat (cellsP PS) - c0)%N)
  | Some g => refineY 6 Fm s g (N.min s (g / 3)) c0
  end.
Lemma chooseY_eq Fm s cs R' : chooseY Fm s (N.of_nat cs) R' = lin3e1b_sim8.choose8 Fm s cs R'.
Proof.
  unfold chooseY, lin3e1b_sim8.choose8. destruct (avail R'); [exact (refineY_eq 6 _ _ _ _ _)|rewrite phiFNH2_eq; exact eq_refl].
Qed.
Definition try_jumpY (v : lmv) : option (rcfg * N) :=
  if room_ok (vR v) then
  match vdec v with
  | Some (Fm, s) =>
    if (0 <? s)%N then if famOKb Fm then if (s <=? lin3e0_fastphi.maxSNW Fm)%N then
      let PS := phiv (vphi v) Fm s in
      if list_nat_eqb (vDg v) (fst PS) then if tail_eqb (vT v) (snd PS) then
        match chooseY Fm s (N.of_nat (lin3s5_absorb.cellsQ PS)) (vR v) with
        | Some (k, PSk, u) =>
          if (k <=? s)%N then
            match rest_take (vR v) u with
            | Some R2 => Some (outY (vL0 v) (vn v + 3 * k) (fst PSk) (snd PSk) R2, lin3e1b_sim9.jcount9 Fm k)
            | None => None
            end
          else None
        | None => None
        end
      else None else None else None else None else None
  | None => None
  end
  else None.
Lemma try_jumpY_eq v : try_jumpY v = try_jump9H v.
Proof.
  unfold try_jumpY, try_jump9H. cbv zeta. destruct (room_ok (vR v)); [|reflexivity]. destruct (vdec v) as [[Fm s]|]; [|reflexivity].
  destruct (0 <? s)%N; [|reflexivity]. destruct (famOKb Fm); [|reflexivity]. destruct (s <=? _)%N; [|reflexivity].
  destruct (list_nat_eqb _ _); [|reflexivity]. destruct (tail_eqb _ _); [|reflexivity].
  rewrite chooseY_eq, choose8H_eq, lin3s5_absorb.cellsQ_eq.
  destruct (lin3e1b_sim8.choose8 _ _ _ _) as [[[k PSk] u]|]; [|reflexivity]. destruct (k <=? s)%N; [|reflexivity].
  destruct (rest_take _ _) as [R2|]; [|reflexivity]. rewrite outY_eq. reflexivity.
Qed.
Definition at_lmY (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match try_jumpY v with
  | Some r => Some r
  | None => match try_round (vn v) (vL0 v) (vX v) (vT v) (vR v) with
            | Some r => Some r
            | None => lin3e1b_sim8.try_sweep (vn v) (vL0 v) (vX v) (vT v) (vR v)
            end
  end.
Lemma at_lmY_eq v c : at_lmY v c = lin3e47_fast.at_lm9W v c.
Proof. rewrite <- at_lm9H_eq. unfold at_lmY, at_lm9H. rewrite try_jumpY_eq. reflexivity. Qed.
Definition mklmvY (c : rcfg) : option lmv :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parseY RR with
      | Some (Dg, T) =>
        match strip (regR Dg T) RR with
        | Some R' => Some (mkvW2 n L0 Dg T R')
        | None => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma mklmvY_eq c : mklmvY c = mklmv c.
Proof. destruct c as [[[q LL] s] RR]. unfold mklmvY, mklmv. rewrite parseY_eq. dmw ltac:(rewrite ?mkvW2_eq, ?regR_eq). Qed.
Definition m9Y (sc : lscfg) : option (lscfg * N) :=
  match sc with
  | ((c, []), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match mklmvY c with
      | Some v => match at_lmY v c with Some (c', k) => Some (((c', []), ZL), k) | None => None end
      | None => None
      end
    else None
  | _ => None
  end.
Lemma m9Y_eq x : m9Y x = m9L x.
Proof.
  rewrite <- m9LW_eq. destruct x as [[c Z] ZL]. destruct c as [[[q LL] s] RR]. unfold m9Y, m9LW. rewrite mklmvY_eq, mklmvW_eq.
  destruct Z; [|reflexivity]. destruct (len2 LL); [|reflexivity]. destruct (mklmv _) as [v|]; [|reflexivity].
  rewrite at_lmY_eq. reflexivity.
Qed.
Definition m9LY : lsmac := liftLRW2 at_lmY atG.
Lemma m9LY_sound : LSound m9LY.
Proof.
  intros x y k H. unfold m9LY in H. rewrite (liftLRW2_eq (fun v c => at_lm9_v v c) at_lmY atG x) in H; [exact (lin3s15_lift.m9LR_sound x y k H)|].
  intros v c. rewrite at_lmY_eq. apply at_lm9W_eq.
Qed.
Definition e_m9Y : lsmac := orF m9Y (orF m9LY (orF lin3s15_lift.fbLR m9fbL)).
Lemma e_m9Y_sound : LSound e_m9Y.
Proof.
  repeat apply orF_sound; [|exact m9LY_sound|exact lin3s15_lift.fbLR_sound|exact m9fbL_sound].
  intros x y k H. rewrite m9Y_eq in H. exact (m9L_sound x y k H).
Qed.

(* ---------- WALK ---------- *)
Definition walkY (x : lscfg) : option (lscfg * N) :=
  let '((c, Z), ZL) := x in
  match c with
  | (C, LL, S1, (S0, a) :: Rr) =>
    if (2 <=? a)%N then
      let '(Tk1, Lr1) := parseToksS LL in
      match (match Lr1 with [] => ZL | _ => [] end) with
      | LTok b m :: ZL1 =>
        if (1 <=? m)%nat then
          let '(Tk2, Lr2, ZL2) := match ZL1 with LRuns L2 :: ZL2 => let '(T2, R2) := parseToksS L2 in (T2, R2, ZL2) | _ => ([], [], ZL1) end in
          Some ((((C, Lr2, S1, lin3s2_level0.pushm S0 2 (lin3s3_ret.retV Tk2 [])),
                  TReg (b + m - 1) m :: map TRun (lin3s3_ret.retV Tk1 (lin3s2_level0.pushm S0 (a - 2) Rr)) ++ Z), ZL2), 0%N)
        else None
      | _ => match Tk1 with
             | [] => None
             | _ => Some ((((C, Lr1, S1, lin3s2_level0.pushm S0 2 (lin3s3_ret.retV Tk1 (lin3s2_level0.pushm S0 (a - 2) Rr))), Z), ZL), 0%N)
             end
      end
    else None
  | _ => None
  end.
Lemma parseS_spec : forall LL Tk Lr, parseToksS LL = (Tk, Lr) -> LL = lin3s3_ret.stackN Tk ++ Lr /\ Forall (le 2) (map N.to_nat Tk).
Proof.
  intros LL Tk Lr H. rewrite <- (parseToksS_eq (length LL) LL (le_n _)) in H. exact (lin3s3_walk.parseToks_spec _ _ _ _ H).
Qed.
Lemma some_pair {A B} (a y : A) (b k : B) : Some (a, b) = Some (y, k) -> y = a /\ k = b.
Proof. intro H. injection H as <- <-. split; reflexivity. Qed.
Theorem walkY_sound : LSound walkY.
Proof.
  intros [[c Z] ZL] y k. unfold walkY. destruct c as [[[q LL] s] RR]. destruct q; try discriminate. destruct s; try discriminate.
  destruct RR as [|[[] a] Rr]; try discriminate. destruct (N.leb_spec 2 a) as [Ha|]; [|discriminate].
  destruct (parseToksS LL) as [Tk1 Lr1] eqn:E1. destruct (parseS_spec _ _ _ E1) as [EL1 HF1].
  assert (HG : match Tk1 with [] => None | _ => Some ((((C, Lr1, S1, lin3s2_level0.pushm S0 2 (lin3s3_ret.retV Tk1 (lin3s2_level0.pushm S0 (a - 2) Rr))), Z), ZL), 0%N) end = Some (y, k) ->
    LB (sdenL (((C, LL, S1, (S0, a) :: Rr), Z), ZL)) (sdenL y) k).
  { destruct Tk1 as [|t Tk1]; [discriminate|]. intro H. apply some_pair in H. destruct H as [-> ->]. apply walkS_gen; [exact EL1|exact HF1|discriminate|exact Ha]. }
  destruct Lr1 as [|r Lr1]; [|exact HG]. destruct ZL as [|[L|b m] ZL1]; try exact HG.
  destruct (Nat.leb_spec 1 m) as [Hm|]; [|discriminate].
  destruct ZL1 as [|[L2|b2 m2] ZL2].
  - intro H. apply some_pair in H. destruct H as [-> ->]. apply (walkS_node Tk1 b m [] [] [] LL []); auto; constructor.
  - destruct (parseToksS L2) as [T2 R2] eqn:E2. destruct (parseS_spec _ _ _ E2) as [EL2 HF2].
    intro H. apply some_pair in H. destruct H as [-> ->]. apply (walkS_node Tk1 b m T2 R2 ZL2 LL); auto. cbn [matL]. rewrite EL2, <- app_assoc. reflexivity.
  - intro H. apply some_pair in H. destruct H as [-> ->]. apply (walkS_node Tk1 b m [] [] (LTok b2 m2 :: ZL2) LL); auto; constructor.
Qed.

(* ---------- window rules, called directly ---------- *)
Definition gVY (gv : lmv -> rcfg -> option (rcfg * N)) (guard : lmv -> bool) : mac := fun c =>
  match mklmvSW2 c with Some v => if guard v then gv v c else None | None => None end.
Lemma gVY_eq gv guard c : gVY gv guard c = lin3e4_loc.gV gv guard c.
Proof. unfold gVY, lin3e4_loc.gV. rewrite mklmvSW2_eq. reflexivity. Qed.
Definition wY (f : mac) : lsmac := liftS (scout1_wlift.liftW f).
Lemma wY_sound f : lin3e4_loc.WLoc f -> LSound (wY f).
Proof. intro H. exact (liftS_sound _ (scout1_wlift.liftW_sound f H)). Qed.
Lemma gVY_wloc gv guard : lin3e4_loc.WLoc (lin3e4_loc.gV gv guard) -> lin3e4_loc.WLoc (gVY gv guard).
Proof. intros H c c' k E. rewrite gVY_eq in E. exact (H c c' k E). Qed.
Definition lVY (g : lmv -> rcfg -> option (rcfg * N)) (guard : lmv -> bool) : lsmac := liftS (fun sc => let '(c, Z) := sc in
    match mklmvSW2 c with
    | Some v => if guard v then match g v c with Some (c', k) => Some ((c', Z), k) | None => None end else None
    | None => None
    end).
Lemma lVY_sound g guard : SMSound (liftV g guard) -> LSound (lVY g guard).
Proof. intro H. apply liftS_sound. intros [c Z] y k E. rewrite mklmvSW2_eq in E. exact (H (c, Z) y k E). Qed.
