(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c1_to_e25_sim c1_to_z09_cross c1_to_z09_fold d0_to_e12_ret
 d27_to_e65_tail d40_to_r20_jumpc e12_to_e17_bval e16_to_e16_chk e17_to_e19_step e17_to_f74_low e3_to_e25_win5 e4_to_scout1_wlift r13_to_r13_tlaw
 r13_to_s11_train r17_to_r17_abs r3_junc_to_macro s9_to_s10_phi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3z09_win.
(* the window test of the train jump (lin3e47_chain.trainChkND) with binary word lengths.  lin3r14_win.validJ converts the unary word length (up to 31,382) eleven times a window;
   here it is converted once a call.   trainChkY = lin3s11_train.trainChkN,  trainStepY = lin3s11_train.trainStep. *)
Import lin3r_rules lin3r_round lin3t_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s4_sim lin3s7_blk
 lin3s7_cells lin3s7_child lin3s8_bor lin3s8_chain lin3s8_absorb lin3r13_tlaw lin3r13_train lin3r14_win lin3r14_train lin3r14_mf lin3s10_lm
 lin3s11_tape lin3s11_frame lin3s11_train lin3s11_chain.
Definition jlY (hN : N) : nat := N.to_nat (N.log2 (4 * hN + 7) / 2 + 1).
Definition validY (nlo : nat) (hN Dlo : N) (j : nat) : bool :=
  if Nat.leb 1 j then if Nat.ltb j nlo then let q := (4 ^ N.of_nat j)%N in if (4 * hN + 7 <? q)%N then (q <=? 256 * (Dlo + 7))%N else false else false else false.
Lemma validY_eq nlo nhi Dlo j : validY nlo (N.of_nat nhi) Dlo j = validJ nlo nhi Dlo j.
Proof. unfold validY, validJ. destruct (Nat.leb 1 j); [|reflexivity]. destruct (Nat.ltb j nlo); [|reflexivity]. cbv zeta. destruct (_ <? _)%N; reflexivity. Qed.
Definition winY1 (nlo : nat) (hN Dlo u : N) (j : nat) : bool := if validY nlo hN Dlo j then lin3e47_chain.winOKD u j else false.
Definition winY (nlo : nat) (hN Dlo u : N) : bool :=
  let j := jlY hN in if winY1 nlo hN Dlo u j then true else if winY1 nlo hN Dlo u (S j) then true
    else if winY1 nlo hN Dlo u (S (S j)) then true else winY1 nlo hN Dlo u (S (S (S j))).
Lemma winY_eq nlo nhi Dlo u : winY nlo (N.of_nat nhi) Dlo u = winAny nlo nhi Dlo u.
Proof.
  rewrite <- lin3e47_chain.winAnyD_eq. unfold winY, lin3e47_chain.winAnyD, winY1. cbv zeta. cbn [existsb].
  change (jlY (N.of_nat nhi)) with (jl nhi). rewrite !validY_eq.
  repeat match goal with |- context [if validJ ?a ?b ?c ?d then _ else _] => destruct (validJ a b c d) end; cbn [andb orb];
  repeat match goal with |- context [lin3e47_chain.winOKD ?a ?b] => destruct (lin3e47_chain.winOKD a b) end; reflexivity.
Qed.
Lemma forallb_extY {A} (f g : A -> bool) l : (forall x, f x = g x) -> forallb f l = forallb g l.
Proof. intro H. induction l as [|a l IH]; [exact eq_refl|]. cbn [forallb]. rewrite H, IH. exact eq_refl. Qed.
Definition trainChkY (P : nat) (T0 D : N) (b : ps) (p0 M : nat) : bool :=
  if Nat.leb 1 M then if Nat.leb M p0 then if (2 * 4 ^ N.of_nat (S p0) <=? T0)%N then
  if (SzN (p0 - (M - 1)) (M - 1) <=? 4 ^ N.of_nat (M - 1) * (T0 + bD b))%N then
  let T0' := Z.of_N (T0 + bD b) in
  let Dlo := (D + 2 - bD b)%N in
  let J := Jw P M in
  let PN := N.of_nat P in
  if forallb (fun k => winY (P + k) (PN + N.of_nat k) Dlo (Z.to_N (UzC T0' p0 k))) (seq 0 (Nat.min M J)) then
    if Nat.leb M J then true else
      let hN := N.of_nat (P + M) in
      if winY P hN Dlo 0 then forallb (fun p => winY P hN Dlo (Z.to_N (vwin p J))) (seq (p0 - M + 1) (S (Nat.min (p0 - J) J) - (p0 - M + 1))) else false
  else false else false else false else false else false.
Lemma trainChkY_eq P T0 D b p0 M : trainChkY P T0 D b p0 M = trainChkN P T0 D b p0 M.
Proof.
  unfold trainChkY, trainChkN. cbv zeta.
  rewrite (forallb_extY (fun k => winY (P + k) (N.of_nat P + N.of_nat k) (D + 2 - bD b) (Z.to_N (UzC (Z.of_N (T0 + bD b)) p0 k)))
                        (fun k => winAny (P + k) (P + k) (D + 2 - bD b) (Z.to_N (UzC (Z.of_N (T0 + bD b)) p0 k))))
    by (intro k; rewrite <- Nat2N.inj_add; apply winY_eq).
  rewrite winY_eq.
  rewrite (forallb_extY (fun p => winY P (N.of_nat (P + M)) (D + 2 - bD b) (Z.to_N (vwin p (Jw P M))))
                        (fun p => winAny P (P + M) (D + 2 - bD b) (Z.to_N (vwin p (Jw P M)))))
    by (intro k; apply winY_eq).
  repeat match goal with |- (if ?x then _ else false) = _ => destruct x; [|rewrite ?andb_false_r; reflexivity] end.
  cbn [andb]. destruct (Nat.leb M (Jw P M)); [reflexivity|]. destruct (winAny P (P + M) _ 0); reflexivity.
Qed.
Definition trainStepY (F : fam) (f : fstate) (p0 k : nat) : option (N * fam * N * fstate) :=
  let '(LP, xm, rho, Dv, b) := f in
  if isChainFam F then if trainChkY (fsP F) (3 * rho - Dv) Dv b p0 k then
    let '(rho', Dv') := regStateF (fsP F) rho Dv b p0 k in
    let F' := famSn k F in
    let LP' := lin3e0_fastphi.LpF (fsP F + k) in
    Some (gS2C p0 k + Dv - Dv' - bD b, F', vOf F' xm LP' rho', (LP', xm, rho', Dv', pDp))%N
  else None else None.
Lemma trainStepY_eq F f p0 k : trainStepY F f p0 k = trainStep F f p0 k.
Proof.
  rewrite <- lin3e47_chain.trainStepW_eq. unfold trainStepY, lin3e47_chain.trainStepW. destruct f as [[[[LP xm] rho] Dv] b].
  rewrite trainChkY_eq, lin3e47_chain.trainChkND_eq. destruct (isChainFam F); [|reflexivity]. cbn [andb]. destruct (trainChkN _ _ _ _ _ _); reflexivity.
Qed.
End lin3z09_win.

Module lin3z09_fin.
(* Over the word map lin3z09_blkw.blkY (constant work per letter). *)
Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s4_sim lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove lin3s14_rsim lin3s19_end lin3s20_junc
 lin3s21_fold lin3e0_sim7 lin3s10_lm lin3s14_rmac1 lin3s14_rmac2 lin3s14_rsweep lin3s14_rfdesc lin3s14_fb lin3s14_sim lin3s17_sim lin3s18_vdesc
 lin3r_rules lin3b2_walk lin3b2_shift lin3s11_chain lin3r_round lin3t_round lin3k_phi lin3b2_fast lin3s17_cross lin3t_rules lin3e12_ret lin3e17_ret
 lin3e9_unit lin3e9_inv lin3e9_ret lin3e12_place lin3e20_zone lin3e20_asc lin3e11_left lin3s22_ident lin3s13_fdacc lin3e44_reach lin3e46_kern
 lin3e47_chain lin3e47_frame lin3s14_ffast lin3s14_fdesc lin3s11_train lin3r13_tlaw lin3r13_train lin3r14_win lin3r14_train lin3r14_mf lin3s7_blk
 lin3s7_cells lin3s7_child lin3s8_bor lin3s8_chain lin3s8_absorb lin3z09_reg.
Set Warnings "-abstract-large-number".
Import lin3e47_fast lin3c6_eng lin3z09_blkw lin3z09_h2 lin3z09_kern lin3z09_win.
Definition usedWQH : fam -> N -> N -> N := usedWQY.
Lemma usedWQH_eq Fm s k : usedWQH Fm s k = lin3s5_vdesc.usedWQ Fm s k.
Proof. exact (usedWQY_eq Fm s k). Qed.
End lin3z09_fin.

Module lin3z09_m9.
(* the phi jump (M9: 99 / 302 / 499 / 332), walk (402) without the length of the left list, and the small window rules (404, 415, 609 .. 613, 600)
   called directly instead of through the dispatcher. *)
(* ---------- M9 ---------- *)
Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s4_sim lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove lin3s14_rsim lin3s19_end lin3s20_junc
 lin3s21_fold lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b2_fast lin3e0_sim7 lin3s10_lm lin3s14_rmac1 lin3s14_rmac2 lin3s14_fb lin3e47_frame
 lin3e47_fast lin3e46_kern lin3z09_blkw lin3z09_reg lin3z09_h2 lin3z09_kern.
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
            | Some R2 => Some (outY (vL0 v) (vn v + 3 * k) (fst PSk) (snd PSk) R2, k)
            | None => None
            end
          else None
        | None => None
        end
      else None else None else None else None else None
  | None => None
  end
  else None.
Lemma try_jumpY_eq v : try_jumpY v = try_jump9_v v.
Proof.
  unfold try_jumpY, try_jump9_v. cbv zeta. destruct (room_ok (vR v)); [|reflexivity]. destruct (vdec v) as [[Fm s]|]; [|reflexivity].
  destruct (0 <? s)%N; [|reflexivity]. destruct (famOKb Fm); [|reflexivity]. destruct (s <=? _)%N; [|reflexivity].
  destruct (list_nat_eqb _ _); [|reflexivity]. destruct (tail_eqb _ _); [|reflexivity].
  rewrite chooseY_eq, lin3s5_absorb.cellsQ_eq.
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
Lemma at_lmY_eq v c : at_lmY v c = at_lm9_v v c.
Proof. unfold at_lmY, at_lm9_v. rewrite try_jumpY_eq. reflexivity. Qed.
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
  destruct x as [[c Z] ZL]. destruct c as [[[q LL] s] RR]. unfold m9Y, m9L. rewrite mklmvY_eq.
  destruct Z; [|reflexivity]. destruct (len2 LL); [|reflexivity]. destruct (mklmv _) as [v|]; [|reflexivity].
  rewrite at_lmY_eq. reflexivity.
Qed.
Definition m9LY : lsmac := liftLRW2 at_lmY atG.
Lemma m9LY_sound : LSound m9LY.
Proof.
  intros x y k H. unfold m9LY in H. rewrite (liftLRW2_eq (fun v c => at_lm9_v v c) at_lmY atG x) in H; [exact (lin3s15_lift.m9LR_sound x y k H)|].
  intros v c. apply at_lmY_eq.
Qed.
Definition e_m9Y : lsmac := orF m9Y (orF m9LY (orF lin3s15_lift.fbLR m9fbL)).
Lemma e_m9Y_sound : LSound e_m9Y.
Proof.
  repeat apply orF_sound; [|exact m9LY_sound|exact lin3s15_lift.fbLR_sound|exact m9fbL_sound].
  intros x y k H. rewrite m9Y_eq in H. exact (m9L_sound x y k H).
Qed.

(* ---------- walk ---------- *)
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
Definition wY (f : mac) : lsmac := liftS (scout1_wlift.liftW f).
Lemma wY_sound f : lin3e4_loc.WLoc f -> LSound (wY f).
Proof. intro H. exact (liftS_sound _ (scout1_wlift.liftW_sound f H)). Qed.
Definition lVY (g : lmv -> rcfg -> option (rcfg * N)) (guard : lmv -> bool) : lsmac := liftS (fun sc => let '(c, Z) := sc in
    match mklmvSW2 c with
    | Some v => if guard v then match g v c with Some (c', k) => Some ((c', Z), k) | None => None end else None
    | None => None
    end).
Lemma lVY_sound g guard : SMSound (liftV g guard) -> LSound (lVY g guard).
Proof. intro H. apply liftS_sound. intros [c Z] y k E. rewrite mklmvSW2_eq in E. exact (H (c, Z) y k E). Qed.
End lin3z09_m9.
