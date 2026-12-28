(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk b2_to_s4_sim c1_to_s8_bor c4_to_e30_gen c4_to_r14_win c6_to_z09_h2 c7_to_z04_vdsum d25_to_s5_absorb
 d27_to_s14_ffast e0_to_e0_fastphi e1b_to_e1b_sim8 e47_to_s17_sim e4_to_s17_fast e50_to_e87_run m3_to_s6_dd r2_to_r6_sym r_to_t_count s14_to_zh_engine.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3z09_kern.
(* Counts of cells for jumps and crossings. *)
Import Lia Individual62 ES_v3 lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3s5_child lin3s7_blk lin3s7_cells lin3z09_word lin3z09_blkw lin3z09_h2 List
 Arith NArith ZArith Bool ListNotations.
Lemma cellsD_mid A w : N.of_nat (cellsD (A ++ dg w ++ [0])%nat) = (N.of_nat (cellsD A) + 6 * N.of_nat (length w) + cellsW w + 3)%N.
Proof. rewrite !cellsD_app, !Nat2N.inj_add, cellsD_dg. cbn [cellsD]. lia. Qed.
Local Open Scope N_scope.
Definition cellsO (P : nat) (s : N) : N := cellO P s.
Lemma cellsO_eq P s : cellsO P s = N.of_nat (cellsD (phiOY P s)).
Proof.
  unfold cellsO. rewrite cellO_ok, phiOY_digits. unfold cellOs. cbv zeta.
  destruct (s =? 0); [|destruct (s <=? lin3e0_fastphi.LpF P)]; rewrite cellY_eq, blkY_eq;
    match goal with |- _ = N.of_nat (cellsD (2 :: ?d :: dg ?w ++ [0])%nat) =>
      change (2 :: d :: dg w ++ [0])%nat with ([2; d] ++ dg w ++ [0])%nat; rewrite (cellsD_mid [2; d]%nat w), blkN_length end; cbn [cellsD]; lia.
Qed.
Definition cellF (Fm : fam) (s : N) : N :=
  match Fm with
  | FE P T => 8 + 6 * ofn P + cellY P s + N.of_nat (tlen T)
  | FO P T => cellsO P s + N.of_nat (tlen T)
  | _ => N.of_nat (lin3s5_absorb.cellsQ (phiFNH2 Fm s))
  end.
Lemma cellF_eq Fm s : cellF Fm s = N.of_nat (lin3s5_absorb.cellsQ (phiFNH2 Fm s)).
Proof.
  destruct Fm as [P T|P T|P|P]; try reflexivity; unfold cellF, lin3s5_absorb.cellsQ; cbn [phiFNH2 fst snd]; rewrite Nat2N.inj_add.
  all: first [rewrite cellsO_eq; reflexivity|idtac].
  all: rewrite ofn_eq, cellY_eq, dgE_eq; change (2 :: dg (blkN P s) ++ [0])%nat with ([2] ++ dg (blkN P s) ++ [0])%nat;
    rewrite (cellsD_mid [2]%nat), blkN_length; cbn [cellsD]; lia.
Qed.

(* ---------- chain / absorb ---------- *)
Definition uY (Fm : fam) (s k c0 : N) : N := 3 * k + cellF Fm (s - k) - c0.
Lemma uY_P Fm s k c0 : uY Fm s k (N.of_nat c0) = lin3s5_absorb.usedP Fm s k c0.
Proof. unfold uY, lin3s5_absorb.usedP. rewrite cellF_eq, lin3s5_absorb.cellsQ_eq, phiFNH2_eq. reflexivity. Qed.
Definition usedWQY (Fm : fam) (s k : N) : N := uY Fm s k (cellF Fm s).
Lemma usedWQY_eq Fm s k : usedWQY Fm s k = lin3s5_vdesc.usedWQ Fm s k.
Proof. unfold usedWQY, uY, lin3s5_vdesc.usedWQ. rewrite !cellF_eq, !phiFNH2_eq. reflexivity. Qed.

(* ---------- child ---------- *)
Lemma phiOY_eq P s : phiOY P s = phiOW P s.
Proof. rewrite phiOY_digits, !blkY_W2. exact eq_refl. Qed.
End lin3z09_kern.

Module lin3z09_win.
(* The window test checks four adjacent binary word lengths. *)
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3s7_child lin3s8_absorb lin3r13_tlaw lin3r13_train lin3r14_win lin3r14_train
 lin3r14_mf lin3s11_train.
Definition winOKD (u : N) (j : nat) : bool :=
  negb (lin3c4_cdiv.rd u (2 * N.of_nat j) =? 3)%N && okb (lin3c4_cdiv.lowWD u j).
Lemma winOKD_eq u j : winOKD u j = winOK u j.
Proof. unfold winOKD, winOK. rewrite lin3c4_cdiv.rd4_eq, lin3c4_cdiv.lowWD_eq. exact eq_refl. Qed.
Definition jlY (hN : N) : nat := N.to_nat (N.log2 (4 * hN + 7) / 2 + 1).
Definition validY (nlo : nat) (hN Dlo : N) (j : nat) : bool :=
  if Nat.leb 1 j then if Nat.ltb j nlo then let q := (4 ^ N.of_nat j)%N in if (4 * hN + 7 <? q)%N then (q <=? 256 * (Dlo + 7))%N else false else false else false.
Lemma validY_eq nlo nhi Dlo j : validY nlo (N.of_nat nhi) Dlo j = validJ nlo nhi Dlo j.
Proof. unfold validY, validJ. destruct (Nat.leb 1 j); [|reflexivity]. destruct (Nat.ltb j nlo); [|reflexivity]. cbv zeta. destruct (_ <? _)%N; reflexivity. Qed.
Definition winY1 (nlo : nat) (hN Dlo u : N) (j : nat) : bool := if validY nlo hN Dlo j then winOKD u j else false.
Definition winY (nlo : nat) (hN Dlo u : N) : bool :=
  let j := jlY hN in if winY1 nlo hN Dlo u j then true else if winY1 nlo hN Dlo u (S j) then true
    else if winY1 nlo hN Dlo u (S (S j)) then true else winY1 nlo hN Dlo u (S (S (S j))).
Lemma winY_eq nlo nhi Dlo u : winY nlo (N.of_nat nhi) Dlo u = winAny nlo nhi Dlo u.
Proof.
  unfold winY, winAny, winY1. cbv zeta. cbn [existsb]. rewrite !winOKD_eq.
  change (jlY (N.of_nat nhi)) with (jl nhi). rewrite !validY_eq.
  repeat match goal with |- context [if validJ ?a ?b ?c ?d then _ else _] => destruct (validJ a b c d) end; cbn [andb orb];
  repeat match goal with |- context [winOK ?a ?b] => destruct (winOK a b) end; reflexivity.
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
Lemma trainChkY_eq P T0 D b p0 M : trainChkY P T0 D b p0 M = trainChk P T0 D b p0 M.
Proof.
  unfold trainChkY, trainChk. cbv zeta. rewrite uz_sign.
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
Lemma trainChkY_sound P rho Dv b p m :
 InvB P rho Dv b -> trainChkY P (3*rho-Dv) Dv b p m = true ->
 (1<=m<=p)%nat /\ exists k rho' Dv',
   fsRun P rho Dv b (regGaps p m) = Some (k,rho',Dv') /\
   regStateF P rho Dv b p m = (rho',Dv') /\ (3*k = gS2C p m+Dv-Dv'-bD b)%N.
Proof.
 intros B E. rewrite trainChkY_eq in E.
 destruct (trainChk_sound _ _ _ _ _ _ B E) as (H & k & rho' & Dv' & T).
 split;[exact H|]. exists k,rho',Dv'. split;[exact T|]. rewrite regStateF_eq.
 exact (regState_ok _ _ _ _ p m _ _ _ B (proj1 H) ltac:(lia) T).
Qed.
(* The guard differs between the two block families. Both then check the
   same gaps and use the same arithmetic state update. *)
Definition checkedTrain (a : bool) (F : fam) (f : fstate) (p m : nat) : option (N * fam * N * fstate) :=
 let '(_,xm,rho,Dv,b) := f in
 if (if a then if isAbsFam F then if Nat.leb 2 (fsP F) then isDp b else false else false else isChainFam F) then
   if trainChkY (fsP F) (3*rho-Dv) Dv b p m then
     let '(rho',Dv') := regStateF (fsP F) rho Dv b p m in
     let F' := famSn m F in
     let LP' := lin3e0_fastphi.LpF (fsP F + m) in
     Some ((gS2C p m+Dv-Dv'-bD b)%N,F',trainValue a F' xm LP' rho',(LP',xm,rho',Dv',pDp))
   else None
 else None.
Definition trainStepY := checkedTrain false.
Definition trainStepAD F f p m := checkedTrain true F f (S p) (S m).

Theorem checkedTrain_sound a F s f p m M R inc F' s' f' l0 n :
 trainInv a F s f -> (m < M)%nat -> (a=false -> (m<p)%nat) ->
 checkedTrain a F f p m = Some (inc,F',s',f') ->
 trainInv a F' s' f' /\
 trainCfg l0 (N.to_nat n) F s (trainTape a p M R) -[tm]->*
 trainCfg l0 (N.to_nat (n+inc)) F' s' (trainTape a (p-m) (M-m) R).
Proof.
 destruct f as [[[[LP xm] rho] Dv] b]. intros I L C H.
 unfold checkedTrain in H. cbv zeta in H.
 destruct (if a then if isAbsFam F then if Nat.leb 2 (fsP F) then isDp b else false else false else isChainFam F);[|discriminate].
 destruct (trainChkY (fsP F) (3*rho-Dv) Dv b p m) eqn:E;[|discriminate].
 assert (Q:LP=LpN (fsP F) /\ InvB (fsP F) rho Dv b).
 { destruct I as (_ & _ & I). destruct a.
   - destruct I as (P & HP & _ & HL & _ & -> & B). destruct (famPT_spec _ _ HP) as [->| ->];split;assumption.
   - exact (proj2 (CInv_InvB _ _ _ _ _ _ _ I)). }
 destruct Q as (-> & B).
 destruct (trainChkY_sound _ _ _ _ _ _ B E) as (P & k & rho' & Dv' & T & E1 & E2).
 rewrite E1, <- E2, lin3e0_fastphi.LpF_eq in H. injection H as <- <- <- <-.
 rewrite N2Nat.inj_add, (Nat.add_comm (N.to_nat n)).
 exact (train_walk a m p M R F s xm rho Dv b k rho' Dv' l0 _ I P L C T).
Qed.
End lin3z09_win.

Module lin3z09_m9.
(* the phi jump (M9: 99 / 302 / 499 / 332) and walk (402) without the length of the left list. *)
(* ---------- M9 ---------- *)
Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove lin3s21_fold lin3r_rules lin3r_round lin3t_round lin3k_phi
 lin3b2_fast lin3s10_lm lin3s14_rmac2 lin3s14_fb lin3e47_frame lin3e47_fast lin3z09_reg lin3z09_h2 lin3z09_kern.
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
(* Build the runs of the new register directly. Each letter writes
   a zero, three ones, or both. *)
Fixpoint writeR (Y:list rt) (r:list run) : list run :=
  match Y with
  | [] => r
  | Tp::t => pushc S0 (writeR t r)
  | a::t =>
    let u := writeR t r in
    let v := match u with (S1,k)::u' => (S1,(k+3)%N)::u' | _ => (S1,3%N)::u end in
    match a with T1 => pushc S0 v | _ => v end
  end.
Lemma writeR_ok Y T : writeR Y (rle_cells (tc T)) = rle_cells (flat Y++tc T).
Proof.
  induction Y as [|[] t IH]; [reflexivity|..]; cbn [flat flat_map rc app rle_cells writeR] in *;
    rewrite IH; try rewrite push111; reflexivity.
Qed.
Definition roundY (n:N) (L0:list run) X T R' : option (rcfg*N) :=
  match roundT X T with
  | Some (Y,T',c) =>
    match rest_take R' (N.of_nat c) with
    | Some R2 => Some ((C,(S0,2%N)::(S1,(n+3)%N)::L0,S1,pushc S0 (writeR Y (rle_cells (tc T')))++R2),1%N)
    | None => None end
  | None => None end.
Lemma roundY_eq n L0 X T R' : roundY n L0 X T R' = try_round n L0 X T R'.
Proof.
  unfold roundY,try_round. destruct (roundT X T) as [[[Y T'] c]|]; [|reflexivity].
  rewrite writeR_ok. destruct (rest_take _ _); reflexivity.
Qed.
Definition at_lmY (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match try_jumpY v with
  | Some r => Some r
  | None => match roundY (vn v) (vL0 v) (vX v) (vT v) (vR v) with
            | Some r => Some r
            | None => lin3e1b_sim8.try_sweep (vn v) (vL0 v) (vX v) (vT v) (vR v)
            end
  end.
Lemma at_lmY_eq v c : at_lmY v c = at_lm9_v v c.
Proof. unfold at_lmY, at_lm9_v. rewrite try_jumpY_eq,roundY_eq. reflexivity. Qed.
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
Definition parseToksS := lin3s3_ret.parseStack (fun _ => false).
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
Lemma some_pair {A B} (a y : A) (b k : B) : Some (a, b) = Some (y, k) -> y = a /\ k = b.
Proof. intro H. injection H as <- <-. split; reflexivity. Qed.
Theorem walkY_sound : LSound walkY.
Proof.
  intros [[c Z] ZL] y k. unfold walkY. destruct c as [[[q LL] s] RR]. destruct q; try discriminate. destruct s; try discriminate.
  destruct RR as [|[[] a] Rr]; try discriminate. destruct (N.leb_spec 2 a) as [Ha|]; [|discriminate].
  destruct (parseToksS LL) as [Tk1 Lr1] eqn:E1. destruct (lin3s3_ret.parseStack_spec _ _ _ _ E1) as [EL1 HF1].
  assert (HG : match Tk1 with [] => None | _ => Some ((((C, Lr1, S1, lin3s2_level0.pushm S0 2 (lin3s3_ret.retV Tk1 (lin3s2_level0.pushm S0 (a - 2) Rr))), Z), ZL), 0%N) end = Some (y, k) ->
    LB (sdenL (((C, LL, S1, (S0, a) :: Rr), Z), ZL)) (sdenL y) k).
  { destruct Tk1 as [|t Tk1]; [discriminate|]. intro H. apply some_pair in H. destruct H as [-> ->]. apply walkS_gen; [exact EL1|exact HF1|discriminate|exact Ha]. }
  destruct Lr1 as [|r Lr1]; [|exact HG]. destruct ZL as [|[L|b m] ZL1]; try exact HG.
  destruct (Nat.leb_spec 1 m) as [Hm|]; [|discriminate].
  destruct ZL1 as [|[L2|b2 m2] ZL2].
  - intro H. apply some_pair in H. destruct H as [-> ->]. apply (walkS_node Tk1 b m [] [] [] LL []); auto; constructor.
  - destruct (parseToksS L2) as [T2 R2] eqn:E2. destruct (lin3s3_ret.parseStack_spec _ _ _ _ E2) as [EL2 HF2].
    intro H. apply some_pair in H. destruct H as [-> ->]. apply (walkS_node Tk1 b m T2 R2 ZL2 LL); auto. cbn [matL]. rewrite EL2, <- app_assoc. reflexivity.
  - intro H. apply some_pair in H. destruct H as [-> ->]. apply (walkS_node Tk1 b m [] [] (LTok b2 m2 :: ZL2) LL); auto; constructor.
Qed.
End lin3z09_m9.

Module lin3z09_fd.
(* the fresh descent (lin3e47_fast.freshDN, up to 31,381 levels, three words of the level's block each) with one short word a level.   At level q with block p the three words are those of LpN p - (m+1), LpN p - (m+3), LpN p - (m+1),
   m = q - p, so the second is the first one of two levels before.
     freshDY = lin3e47_fast.freshDN,   try_fdescY = lin3s14_fdesc.try_fdescS *)
(* cells of the word and "no B+ in it" in one pass; ls = the values LpN i below, highest first *)
Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s11_frame lin3s14_ltape lin3s14_lmove lin3s10_lm lin3t_round lin3k_phi lin3b2_fast lin3s13_fdacc lin3s14_fdesc
 lin3s14_ffast lin3e47_fast lin3z09_reg lin3z09_kern.
Local Open Scope N_scope.
Fixpoint ceL (ls : list N) (rho c : N) (e : bool) : N * bool :=
  match ls with
  | [] => (c, e)
  | l :: ls' =>
    if rho =? 0 then ceL ls' (l - 1) (c + 2) e
    else if rho <=? l then ceL ls' (rho - 1) (c + 1) e
    else if rho <=? 2 * l then ceL ls' (rho - l - 1) c e
    else if rho =? 2 * l + 1 then ceL ls' (l - 1) (c + 3) false
    else if rho <=? 3 * l + 1 then ceL ls' (rho - 2 * l - 2) (c + 2) e
    else ceL ls' (rho - 3 * l - 2) (c + 1) e
  end.
Fixpoint noBp (w : list ps) : bool := match w with [] => true | pBp :: _ => false | _ :: v => noBp v end.
Lemma rnd_noBp w b : snd (rndc b w) = noBp w.
Proof. induction w as [|x w IH]; [reflexivity|]. destruct x; cbn [rndc noBp]; try reflexivity; destruct (rndc b w) as [[w' c] e]; exact IH. Qed.
Lemma ceL_ok p : forall rho c e, ceL (lpsL p) rho c e = (c + lin3s7_blk.cellsW (blkN p rho), if noBp (blkN p rho) then e else false).
Proof.
  induction p as [|p IH]; intros rho c e; cbn [lpsL ceL blkN]; [cbn; f_equal; lia|]. cbv zeta.
  repeat match goal with |- context [if ?b then ceL _ _ _ _ else _] => destruct b end; rewrite IH; cbn [lin3s7_blk.cellsW lin3s7_blk.ccl noBp]; f_equal; try lia.
  destruct (noBp _); reflexivity.
Qed.
Definition cR (p : nat) (r : N) : N := lin3s7_blk.cellsW (blkN p (LpN p - r)).
Lemma ceL_cR p r : ceL (lpsL p) (LpN p - r) 0 true = (cR p r, snd (rnd (blkN p (LpN p - r)))).
Proof. rewrite ceL_ok. unfold cR, rnd. rewrite rnd_noBp, N.add_0_l. destruct (noBp _); reflexivity. Qed.

(* the block of the level before, with its numbers *)
Inductive blk0 := B0 (p : nat) (pN : N) (ls : list N) (Lp A0 A1 : N).
Definition mkB (p : nat) : blk0 := B0 p (N.of_nat p) (lpsL p) (LpN p) (LpN p + N.of_nat p) (match p with S (S p') => LpN (S p') + N.of_nat (S p') | _ => 0 end).
Lemma LpN_mono i : forall j, (i <= j)%nat -> LpN i <= LpN j.
Proof. induction j as [|j IH]; intro H; [replace i with 0%nat by lia; lia|]. destruct (Nat.eq_dec i (S j)) as [->|]; [lia|]. specialize (IH ltac:(lia)). cbn [LpN]. lia. Qed.
Lemma findpN_hit q p0 : (p0 < q)%nat -> 3 + N.of_nat q <= LpN p0 + N.of_nat p0 -> LpN (p0 - 1) + N.of_nat (p0 - 1) < 3 + N.of_nat q ->
  forall fuel p, (p <= p0)%nat -> (p0 - p < fuel)%nat -> findpN fuel p q (N.of_nat q) = Some p0.
Proof.
  intros H1 H2 H3. induction fuel as [|f IH]; intros p Hp Hf; [lia|]. cbn [findpN].
  destruct (Nat.ltb_spec p q); [|lia]. destruct (N.leb_spec (3 + (N.of_nat q - N.of_nat p)) (LpN p)) as [L|L].
  - destruct (Nat.eq_dec p p0) as [->|N0]; [reflexivity|]. exfalso. pose proof (LpN_mono p (p0 - 1) ltac:(lia)). lia.
  - destruct (Nat.eq_dec p p0) as [->|N0]; [lia|]. apply IH; lia.
Qed.
Definition hitB (t : blk0) (qN : N) : bool :=
  match t with B0 p pN ls Lp A0 A1 => if pN <? qN then if 3 + qN <=? A0 then if A1 <? 3 + qN then Nat.ltb p 64 else false else false else false end.
Lemma hitB_ok p q : (1 <= p)%nat -> hitB (mkB p) (N.of_nat q) = true -> findpN 64 1 q (N.of_nat q) = Some p.
Proof.
  intros Hp H. unfold hitB, mkB in H.
  destruct (N.ltb_spec (N.of_nat p) (N.of_nat q)); [|discriminate]. destruct (N.leb_spec (3 + N.of_nat q) (LpN p + N.of_nat p)); [|discriminate].
  destruct (_ <? _) eqn:E in H; [|discriminate]. apply N.ltb_lt in E. apply Nat.ltb_lt in H.
  apply findpN_hit; try lia. destruct p as [|[|p]]; [lia|cbn [Nat.sub LpN]; lia|]. replace (S (S p) - 1)%nat with (S p) by lia. exact E.
Qed.
Lemma findpN_ge fuel : forall p q qN r, findpN fuel p q qN = Some r -> (p <= r < q)%nat.
Proof.
  induction fuel as [|f IH]; intros p q qN r H; [discriminate|]. cbn [findpN] in H. destruct (Nat.ltb_spec p q); [|discriminate].
  destruct (_ <=? _); [injection H as <-; lia|]. apply IH in H. lia.
Qed.
Definition lvlY (t : blk0) (b qN : N) : N * option Z :=
  match t with B0 p pN ls Lp _ _ =>
    let m := qN - pN in
    let '(c, e) := ceL ls (Lp - (1 + m)) 0 true in
    (c, if N.log2 (m + b + 6) <? 2 * qN + 3 then Some (Z.of_N c - Z.of_N b + (if e then 4 else 0) - 6)%Z else None)
  end.
Definition missB (t : blk0) (r : N) : N := match t with B0 p _ ls Lp _ _ => fst (ceL ls (Lp - r) 0 true) end.
Definition pNB (t : blk0) : N := match t with B0 _ pN _ _ _ _ => pN end.
Fixpoint freshDY (fuel q : nat) (qN : N) (t : blk0) (a b : N) (acc : Z) : option Z :=
  if Nat.ltb q 2 then Some acc else
  match fuel with
  | O => None
  | S f =>
    if hitB t qN then
      let '(c, d) := lvlY t b qN in
      match d with Some d => freshDY f (Nat.pred q) (N.pred qN) t c a (acc + d) | None => None end
    else
      match findpN 64 1 q qN with
      | Some p =>
        let t' := mkB p in
        let m := qN - pNB t' in
        let '(c, d) := lvlY t' (missB t' (3 + m)) qN in
        match d with Some d => freshDY f (Nat.pred q) (N.pred qN) t' c (missB t' (2 + m)) (acc + d) | None => None end
      | None => None
      end
  end.
Lemma lvlY_ok p q : findpN 64 1 q (N.of_nat q) = Some p ->
  lvlY (mkB p) (cR p (3 + (N.of_nat q - N.of_nat p))) (N.of_nat q) = (cR p (1 + (N.of_nat q - N.of_nat p)), lvlDN q (N.of_nat q)).
Proof.
  intro F. pose proof (findpN_ge _ _ _ _ _ F) as R. unfold lvlY, mkB. rewrite ceL_cR. unfold lvlDN. rewrite F. unfold dBN, fbAN, fbBN, fbCN.
  replace (2 + (N.of_nat q - N.of_nat p - 1)) with (1 + (N.of_nat q - N.of_nat p)) by lia.
  fold (cR p (3 + (N.of_nat q - N.of_nat p))). fold (cR p (1 + (N.of_nat q - N.of_nat p))). f_equal.
  destruct (_ <? _); [|reflexivity]. f_equal. destruct (snd (rnd _)); lia.
Qed.
Lemma missB_ok p r : missB (mkB p) r = cR p r.
Proof. unfold missB, mkB. rewrite ceL_cR. reflexivity. Qed.
Lemma freshDY_ok fuel : forall q p a b acc, (1 <= p)%nat ->
  ((p < q)%nat -> a = cR p (2 + (N.of_nat q - N.of_nat p)) /\ b = cR p (3 + (N.of_nat q - N.of_nat p))) ->
  freshDY fuel q (N.of_nat q) (mkB p) a b acc = match freshDN fuel q (N.of_nat q) with Some z => Some (acc + z)%Z | None => None end.
Proof.
  induction fuel as [|f IH]; intros q p a b acc Hp I; cbn [freshDY freshDN]; destruct (Nat.ltb_spec q 2) as [Hq|Hq]; try reflexivity; try (f_equal; lia).
  assert (St : forall p', findpN 64 1 q (N.of_nat q) = Some p' -> (match lvlDN q (N.of_nat q) with
      | Some d => freshDY f (Nat.pred q) (N.pred (N.of_nat q)) (mkB p') (cR p' (1 + (N.of_nat q - N.of_nat p'))) (cR p' (2 + (N.of_nat q - N.of_nat p'))) (acc + d)
      | None => None end) = match (match lvlDN q (N.of_nat q), freshDN f (q - 1) (N.of_nat q - 1) with Some d, Some Dz => Some (d + Dz)%Z | _, _ => None end) with
         Some z => Some (acc + z)%Z | None => None end).
  { intros p' F. pose proof (findpN_ge _ _ _ _ _ F) as R. destruct (lvlDN _ _) as [d|]; [|reflexivity].
    replace (N.pred (N.of_nat q)) with (N.of_nat (Nat.pred q)) by lia. replace (N.of_nat q - 1) with (N.of_nat (q - 1)) by lia. replace (q - 1)%nat with (Nat.pred q) by lia.
    rewrite IH; [destruct (freshDN _ _ _); [f_equal; lia|reflexivity]|lia|]. intro G. split; f_equal; lia. }
  destruct (hitB (mkB p) (N.of_nat q)) eqn:H.
  - pose proof (hitB_ok _ _ Hp H) as F. pose proof (findpN_ge _ _ _ _ _ F) as R. destruct (I ltac:(lia)) as [-> ->]. rewrite lvlY_ok by exact F. apply St. exact F.
  - destruct (findpN 64 1 q (N.of_nat q)) as [p'|] eqn:F.
    + cbv zeta. rewrite !missB_ok. change (pNB (mkB p')) with (N.of_nat p'). rewrite lvlY_ok by exact F. apply St. reflexivity.
    + unfold lvlDN. rewrite F. reflexivity.
Qed.
Definition freshD0 (f q : nat) : option Z := freshDY f q (N.of_nat q) (mkB 1) (cR 1 (2 + (N.of_nat q - 1))) (cR 1 (3 + (N.of_nat q - 1))) 0.
Lemma freshD0_eq f q : freshD0 f q = freshDN f q (N.of_nat q).
Proof. unfold freshD0. rewrite freshDY_ok; [destruct (freshDN _ _ _); reflexivity|lia|]. intros _. split; reflexivity. Qed.

Local Close Scope N_scope.
Definition fastRestY (f q : nat) (T : tailT) (G0 A : N) : option (nat * N * N * N) :=
  if (Nat.leb 2 q && Nat.leb (q - 1) f && tailOK T)%bool then
    match freshD0 f q with
    | Some Dz =>
      let tot := (A + Z.to_N (Z.of_N (geoN q) + Dz))%N in
      if (tot <=? G0)%N then Some (1%nat, fresh 1, 2%N, tot) else None
    | None => None
    end
  else None.
Lemma fastRestY_spec f q T G0 A r : fastRestY f q T G0 A = Some r -> fdescS f q T (fresh q) 2 G0 A = r.
Proof. unfold fastRestY. rewrite freshD0_eq, freshDN_eq. exact (fastRest_spec f q T G0 A r). Qed.
(* one level, with the cells counted without the word *)
Definition flevelY (q : nat) (T : tailT) (s : N) : option N :=
  if (tail_eqb T tE || tail_eqb T t1)%bool then
    match lin3s9_fresh.findp 64 1 q with
    | Some p =>
      if (s =? 2 * lin3e0_fastphi.LpF q - 2)%N then Some (lin3s9_fresh.freshB q p)
      else Some (usedWQY (FO q T) s s + lin3s9_flev.cF q p)%N
    | None => flevelB6 q T s
    end
  else flevelB6 q T s.
Lemma flevelY_eq q T s : flevelY q T s = flevelB10 q T s.
Proof. unfold flevelY, flevelB10. rewrite usedWQY_eq. reflexivity. Qed.
Definition fdescFY (fuel q : nat) (T : tailT) (s n G0 A : N) : nat * N * N * N :=
  match fuel with
  | O => (q, s, n, A)
  | S f =>
    if Nat.leb 2 q then
      match flevelY q T s with
      | Some b => if (A + b <=? G0)%N then
                    match fastRestY f (q - 1) T G0 (A + b)%N with
                    | Some r => r
                    | None => fdescS f (q - 1) T (fresh (q - 1)) 2%N G0 (A + b)%N
                    end
                  else (q, s, n, A)
      | None => (q, s, n, A)
      end
    else (q, s, n, A)
  end.
Lemma fdescFY_eq fuel q T s n G0 A : fdescFY fuel q T s n G0 A = fdescS fuel q T s n G0 A.
Proof.
  destruct fuel as [|f]; [reflexivity|]. cbn [fdescFY fdescS]. rewrite flevelY_eq. destruct (Nat.leb 2 q); [|reflexivity]. destruct (flevelB10 q T s) as [b|]; [|reflexivity].
  destruct (_ <=? _)%N; [|reflexivity]. destruct (fastRestY _ _ _ _ _) as [r|] eqn:E; [|reflexivity]. symmetry. exact (fastRestY_spec _ _ _ _ _ _ E).
Qed.
Definition fdesc_outY (v : lmv) (G : N) (Rt : option (list run)) : option (rcfg * list litem) :=
  match vdec v with
  | Some (FO q Tq, s) =>
    if ((2 <=? q)%nat && (s <=? 2 * lin3e0_fastphi.LpF q)%N && list_nat_eqb (vDg v) (fst (phiv (vphi v) (FO q Tq) s)))%bool then
      match fdescFY q q (vT v) s (vn v) G 0%N with
      | (q', s', n', A') =>
        if Nat.leb (q' + 3) q then
          Some (lm_out (lin3s3_ret.stackN (toksN (S q') 1)) n' (enc (lin3e1b_fastphi2.phiONW2 q' s')) (vT v)
                  (match Rt with Some Rr => pushn S0 (G - A')%N Rr | None => [] end),
                [LTok (S (S q')) (q - 2 - q'); LRuns (lin3s3_ret.stackN [2%N; lin3s9_tok.tokT q s (vn v)] ++ vL0 v)])
        else None
      end
    else None
  | _ => None
  end.
Lemma fdesc_outY_eq v G Rt : fdesc_outY v G Rt = fdesc_outS v G Rt.
Proof.
  unfold fdesc_outY, fdesc_outS. destruct (vdec v) as [[[P T'|q Tq|P|P] s]|]; try reflexivity. rewrite fdescFY_eq.
  destruct (_ && _)%bool; [|reflexivity]. destruct (fdescS _ _ _ _ _ _ _) as [[[q' s'] n'] A']. reflexivity.
Qed.
Definition try_fdescY (v : lmv) (c : rcfg) : option (rcfg * list litem) :=
  if (tail_eqb (vT v) tE || tail_eqb (vT v) t1)%bool then
  match vR v with
  | (S0, G) :: Rt => fdesc_outY v G (Some Rt)
  | [] => fdesc_outY v (N.shiftl 1 (N.of_nat (2 * length (vDg v) + 8))) None
  | _ => None
  end
  else None.
Lemma try_fdescY_eq v c : try_fdescY v c = try_fdescS v c.
Proof. unfold try_fdescY, try_fdescS. destruct (_ || _)%bool; [|reflexivity]. destruct (vR v) as [|[[] G] Rt]; rewrite ?fdesc_outY_eq; reflexivity. Qed.
Definition fd13G (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match lin3s10_lm.try_fdescB_v v c with
  | Some r => Some r
  | None => match try_fdescY v c with
            | Some (c1, ZL) => Some (appL c1 (lin3z04_vdsum.matF ZL), 0%N)
            | None => lin3s13_fdacc.try_fdesc12_vA v c
            end
  end.
Lemma fd13G_eq v c : fd13G v c = try_fdesc13_vA v c.
Proof.
  unfold fd13G, try_fdesc13_vA. destruct (try_fdescB_v v c); [reflexivity|]. rewrite try_fdescY_eq. destruct (try_fdescS v c) as [[c1 ZL]|] eqn:E; [|reflexivity].
  apply try_fdescS_spec in E. rewrite lin3z04_vdsum.matF_eq, E. reflexivity.
Qed.
Definition fd13Y : lsmac := lin3z09_h2.liftLRW2 fd13G lin3s14_rfdesc.len3.
Lemma fd13Y_sound : LSound fd13Y.
Proof.
  intros x y k H. unfold fd13Y in H.
  rewrite (lin3z09_h2.liftLRW2_eq try_fdesc13_vA _ _ x fd13G_eq) in H.
  exact (lin3e47_frame.fd13T_sound x y k H).
Qed.
Definition fdescLRY (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, Z), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match lin3z09_h2.mklmvSW2 c with
      | Some v => if lin3s14_rfdesc.len3 v then match try_fdescY v c with Some (c1, ZL1) => Some (((c1, Z), ZL1 ++ ZL), 0%N) | None => None end
                  else None
      | None => None
      end
    else None
  end.
Lemma fdescLRY_eq x : fdescLRY x = lin3s15_lift.fdescLR x.
Proof.
  destruct x as [[[[[q LL] s] RR] Z] ZL]. unfold fdescLRY, lin3s15_lift.fdescLR. rewrite lin3z09_h2.mklmvSW2_eq.
  destruct (len2 LL); [|reflexivity]. destruct (mklmvS _) as [v|]; [|reflexivity]. rewrite try_fdescY_eq. reflexivity.
Qed.
Definition fdescBlY (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, []), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match lin3z09_m9.mklmvY c with
      | Some v => match try_fdescY v c with
                  | Some (c1, [t; LRuns l]) => Some (((c1, []), t :: LRuns l :: ZL), 0%N)
                  | _ => None
                  end
      | None => None
      end
    else None
  | _ => None
  end.
Lemma fdescBlY_eq x : fdescBlY x = lin3e47_frame.fdescBl x.
Proof.
  destruct x as [[[[[q LL] s] RR] Z] ZL]. unfold fdescBlY, lin3e47_frame.fdescBl. rewrite lin3z09_m9.mklmvY_eq.
  destruct Z; [|reflexivity]. destruct (len2 LL); [|reflexivity]. destruct (mklmv _) as [v|]; [|reflexivity]. rewrite try_fdescY_eq. reflexivity.
Qed.
Definition fd300Y : lsmac := lin3e47_frame.orF fdescLRY fdescBlY.
Lemma fd300Y_sound : LSound fd300Y.
Proof.
  intros x y k H. apply (lin3e47_frame.orF_sound _ _ lin3s15_lift.fdescLR_sound lin3e47_frame.fdescBl_sound x y k). rewrite <- H.
  unfold fd300Y, lin3e47_frame.orF. rewrite fdescLRY_eq, fdescBlY_eq. reflexivity.
Qed.
End lin3z09_fd.

Module lin3zh_pack.
(* the two packed rules of the run for long trains of blocks: 407 (chain, words ending in tE) and 437 (absorb, words ending in t1).
   Both are one loop over the blocks right of the word; a step passes one block by arithmetic on (length, position, defect), or a whole regular train.
   Any other block stops the loop: the script goes on there with the single rules. *)
Import lin3s21_fold lin3s14_rmac2 lin3b2_shift lin3s14_ffast lin3r13_tlaw lin3s7_blk lin3s8_bor lin3e47_fast lin3r_rules lin3r_round lin3t_round lin3k_phi
 lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s7_child lin3s8_chain lin3s8_absorb lin3r14_win lin3r14_train lin3s10_lm lin3s11_tape lin3s11_frame
 lin3s11_train lin3s11_chain lin3s14_ltape lin3s14_lmove lin3e47_frame lin3z09_reg lin3z09_win lin3z09_h2.
Definition stepF : Type := fam -> option fstate -> list run -> option (N * fam * N * fstate * list run).
Definition loopF : Type := fam -> N -> option fstate -> N -> list run -> list titem -> option sst.
(* one block, or the next item of the tape written out *)
Definition blockS (st : stepF) : loopF := fun F s f n R Z =>
  if len4 R then
    match st F f R with
    | Some (inc, F2, s2, f2, R2) => Some (F2, s2, Some f2, (n + inc)%N, R2, Z, 1%nat)
    | None => None
    end
  else
    match unfold1 Z with
    | Some (rs, Z1) => Some (F, s, f, n, R ++ rs, Z1, 0%nat)
    | None => None
    end.
Definition chainS : loopF := fun F s f n R Z =>
  match Z, R with
  | TReg p0 M :: Z', [] =>
    match f with
    | Some f0 =>
      let k := Nat.min (M - 1) (p0 - 1) in
      match (if Nat.leb 1 k then trainStepY F f0 p0 k else None) with
      | Some (inc, F2, s2, f2) => Some (F2, s2, Some f2, (n + inc)%N, [], TReg (p0 - k) (M - k) :: Z', 1%nat)
      | None =>
        match unfold1 Z with
        | Some (rs, Z1) => match unfold1 Z1 with Some (rs2, Z2) => Some (F, s, f, n, rs ++ rs2, Z2, 0%nat) | None => None end
        | None => None
        end
      end
    | None => None
    end
  | TReg p0 M :: Z', [(S0, G); (S1, six)] =>
    if ((six =? 6)%N && (G =? 6 * lin3e0_fastphi.LpF (S p0))%N)%bool
    then Some (F, s, f, n, [], TReg (S p0) (S M) :: Z', 0%nat)
    else blockS lin3c4_cdiv.chOD F s f n R Z
  | _, _ => blockS lin3c4_cdiv.chOD F s f n R Z
  end.
Definition absS : loopF := fun F s a n R Z =>
  match Z, R, a with
  | TReg p0 M :: Z', [(S0, G); (S1, six)], Some a0 =>
    if ((six =? 6)%N && (G + 4 =? 6 * lin3e0_fastphi.LpF (S p0))%N && Nat.leb 1 M)%bool then
      let k := Nat.min (M - 1) p0 in
      match trainStepAD F a0 p0 k with
      | Some (inc, F2, s2, a2) =>
        Some (F2, s2, Some a2, (n + inc)%N, [(S0, (6 * LpN (p0 - k) - 4)%N); (S1, 6%N)],
              TReg (Nat.pred (p0 - k)) (M - k - 1) :: Z', 1%nat)
      | None => blockS lin3c4_cdiv.absOD F s a n R Z
      end
    else blockS lin3c4_cdiv.absOD F s a n R Z
  | _, _, _ => blockS lin3c4_cdiv.absOD F s a n R Z
  end.
Definition Inv (I : fam -> N -> option fstate -> Prop) (F : fam) (s : N) (f : option fstate) : Prop := famOK F /\ (s <= maxSN F)%N /\ I F s f.
Definition LoopOK (I : fam -> N -> option fstate -> Prop) (g : loopF) : Prop :=
  forall F s f n R Z F2 s2 f2 n2 R2 Z2 d l0, Inv I F s f -> g F s f n R Z = Some (F2, s2, f2, n2, R2, Z2, d) ->
  Inv I F2 s2 f2 /\ runR l0 F s n R Z -[tm]->* runR l0 F2 s2 n2 R2 Z2.
Lemma blockS_sound I (st : stepF) :
  (forall F s f R inc F2 s2 f2 R2 l0 n, Inv I F s f -> st F f R = Some (inc, F2, s2, f2, R2) ->
     Inv I F2 s2 (Some f2) /\ cfgR l0 n (enc (fst (phiFN F s))) (tc (snd (phiFN F s)) *> den R 0inf) -[tm]->*
       cfgR l0 (N.to_nat inc + n) (enc (fst (phiFN F2 s2))) (tc (snd (phiFN F2 s2)) *> den R2 0inf)) ->
  (forall F f R inc F2 s2 f2 R2 X, len4 R = true -> st F f R = Some (inc, F2, s2, f2, R2) -> st F f (R ++ X) = Some (inc, F2, s2, f2, R2 ++ X)) ->
  LoopOK I (blockS st).
Proof.
  intros HS HA F s f n R Z F2 s2 f2 n2 R2 Z2 d l0 HI. unfold blockS. destruct (len4 R) eqn:HL.
  - destruct (st F f R) as [[[[[inc F3] s3] f3] R3]|] eqn:E; [|discriminate]. intro H. injection H as <- <- <- <- <- <- _.
    destruct (HS _ _ _ _ _ _ _ _ _ l0 (N.to_nat n) HI (HA _ _ _ _ _ _ _ _ (matI Z) HL E)) as [H1 H2]. split; [exact H1|].
    unfold runR. replace (N.to_nat (n + inc)) with (N.to_nat inc + N.to_nat n)%nat by lia. exact H2.
  - destruct (unfold1 Z) as [[rs Z1]|] eqn:E; [|discriminate]. intro H. injection H as <- <- <- <- <- <- _.
    split; [exact HI|]. unfold runR. rewrite (unfold1_spec _ _ _ E), app_assoc. apply evstep_refl.
Qed.
Lemma chOD_app F f R inc F2 s2 f2 R2 X : len4 R = true -> lin3c4_cdiv.chOD F f R = Some (inc, F2, s2, f2, R2) ->
  lin3c4_cdiv.chOD F f (R ++ X) = Some (inc, F2, s2, f2, R2 ++ X).
Proof. rewrite !lin3c4_cdiv.chOD_eq. apply chO_app. Qed.
Lemma absOD_app F a R inc F2 s2 a2 R2 X : len4 R = true -> lin3c4_cdiv.absOD F a R = Some (inc, F2, s2, a2, R2) ->
  lin3c4_cdiv.absOD F a (R ++ X) = Some (inc, F2, s2, a2, R2 ++ X).
Proof.
  destruct a as [[[[[LP xm] rho] Dv] b]|]; [|discriminate]. cbn [lin3c4_cdiv.absOD]. unfold lin3c4_cdiv.absFD.
  destruct (famPT F) as [P|]; [|discriminate]. destruct R as [|[[] G] [|[[] m] [|[[] h] [|r R']]]]; cbn [len4]; try discriminate.
  intros _. cbn [app]. destruct (_ && _)%bool; [|discriminate].
  destruct (lin3c4_cdiv.fastStep8D P rho Dv pDp (G + 4)) as [[[k1 rho2] D2]|]; [|discriminate].
  intro H. injection H as <- <- <- <- <-. rewrite <- (pushn_app _ _ (r :: R') X) by congruence. reflexivity.
Qed.
Lemma chainB_sound : LoopOK CInv (blockS lin3c4_cdiv.chOD).
Proof.
  apply blockS_sound; [|exact chOD_app]. intros F s f R inc F2 s2 f2 R2 l0 n (HF & Hs & HC) E. rewrite lin3c4_cdiv.chOD_eq in E.
  destruct (chO_sound F s f R inc F2 s2 f2 R2 l0 n HC E) as (A & B & C & D). exact (conj (conj A (conj B C)) D).
Qed.
Lemma absB_sound : LoopOK AInvO (blockS lin3c4_cdiv.absOD).
Proof.
  apply blockS_sound; [|exact absOD_app]. intros F s f R inc F2 s2 f2 R2 l0 n (HF & Hs & HA) E.
  destruct f as [a0|]; [|discriminate]. cbn [lin3c4_cdiv.absOD] in E. rewrite lin3c4_cdiv.absFD_eq in E.
  destruct (absF_sound F s a0 R inc F2 s2 f2 R2 l0 n Hs HA E) as (A & B & C & D). exact (conj (conj A (conj B C)) D).
Qed.
Lemma chainS_sound : LoopOK CInv chainS.
Proof.
  intros F s f n R Z F2 s2 f2 n2 R2 Z2 d l0 HI. pose proof HI as (HF & Hs & HC). unfold chainS.
  destruct Z as [|[r|p0 M] Z']; [apply chainB_sound; exact HI|apply chainB_sound; exact HI|].
  destruct R as [|[[] G] [|[[] six] [|r3 R3]]]; try (apply chainB_sound; exact HI).
  - destruct f as [f0|]; [|discriminate]. set (k := Nat.min (M - 1) (p0 - 1)).
    destruct (if Nat.leb 1 k then trainStepY F f0 p0 k else None) as [[[[inc F3] s3] f3]|] eqn:Et.
    + destruct (Nat.leb 1 k) eqn:Ek; [|discriminate].
      intro H. injection H as <- <- <- <- <- <- _. apply Nat.leb_le in Ek.
      exact (checkedTrain_sound false F s f0 p0 k M (matI Z') inc F3 s3 f3 l0 n HI
               ltac:(lia) ltac:(intros;lia) Et).
    + destruct (unfold1 (TReg p0 M :: Z')) as [[rs Z1]|] eqn:E1; [|discriminate].
      destruct (unfold1 Z1) as [[rs2 Z2']|] eqn:E2; [|discriminate]. intro H. injection H as <- <- <- <- <- <- _.
      split; [exact HI|]. unfold runR. cbn [app].
      rewrite (unfold1_spec _ _ _ E1), (unfold1_spec _ _ _ E2), app_assoc. apply evstep_refl.
  - destruct ((six =? 6)%N && (G =? 6 * lin3e0_fastphi.LpF (S p0))%N)%bool eqn:Eb; [|apply chainB_sound; exact HI].
    apply andb_prop in Eb as [E6 EG]. apply N.eqb_eq in E6. apply N.eqb_eq in EG. rewrite lin3e0_fastphi.LpF_eq in EG. subst six G.
    intro H. injection H as <- <- <- <- <- <- _. split; [exact HI|]. unfold runR. cbn [app]. rewrite <- fold1_spec. apply evstep_refl.
Qed.
Lemma absS_sound : LoopOK AInvO absS.
Proof.
  intros F s a n R Z F2 s2 a2 n2 R2 Z2 d l0 HI. pose proof HI as (HF & Hs & HA). unfold absS.
  destruct Z as [|[r|p0 M] Z']; [apply absB_sound; exact HI|apply absB_sound; exact HI|].
  destruct R as [|[[] G] [|[[] six] [|r3 R3]]]; try (apply absB_sound; exact HI).
  destruct a as [a0|]; [|apply absB_sound; exact HI].
  destruct ((six =? 6)%N && (G + 4 =? 6 * lin3e0_fastphi.LpF (S p0))%N && Nat.leb 1 M)%bool eqn:Eb; [|apply absB_sound; exact HI].
  cbv zeta. set (k := Nat.min (M - 1) p0).
  destruct (trainStepAD F a0 p0 k) as [[[[inc F3] s3] a3]|] eqn:Et; [|apply absB_sound; exact HI].
  intro H. injection H as <- <- <- <- <- <- _.
  apply andb_prop in Eb as [Eb E1]. apply andb_prop in Eb as [E6 EG].
  apply N.eqb_eq in E6. apply N.eqb_eq in EG. apply Nat.leb_le in E1. subst six. rewrite lin3e0_fastphi.LpF_eq in EG.
  replace G with (6 * LpN (S p0) - 4)%N by lia.
  replace (M-k-1)%nat with (Nat.pred (M-k)) by lia.
  exact (checkedTrain_sound true F s a0 (S p0) (S k) (S M) (matI Z') inc F3 s3 a3 l0 n HI
           ltac:(lia) ltac:(discriminate) Et).
Qed.
Fixpoint loop (g : loopF) (fuel : nat) (F : fam) (s : N) (f : option fstate) (n : N) (R : list run) (Z : list titem) (st : nat) :
  fam * N * N * list run * list titem * nat :=
  match fuel with
  | O => (F, s, n, R, Z, st)
  | S fl => match g F s f n R Z with Some (F2, s2, f2, n2, R2, Z2, d) => loop g fl F2 s2 f2 n2 R2 Z2 (d + st) | None => (F, s, n, R, Z, st) end
  end.
Lemma loop_sound I g : LoopOK I g -> forall fuel F s f n R Z st F' s' n' R' Z' st' l0, Inv I F s f ->
  loop g fuel F s f n R Z st = (F', s', n', R', Z', st') -> runR l0 F s n R Z -[tm]->* runR l0 F' s' n' R' Z'.
Proof.
  intros HG fuel. induction fuel as [|fl IH]; intros F s f n R Z st F' s' n' R' Z' st' l0 HI H; cbn [loop] in H.
  - injection H as <- <- <- <- <- _. apply evstep_refl.
  - destruct (g F s f n R Z) as [[[[[[[F2 s2] f2] n2] R2] Z2] d]|] eqn:E.
    + destruct (HG _ _ _ _ _ _ _ _ _ _ _ _ _ l0 HI E) as [HI2 R1]. eapply evstep_trans; [exact R1|]. exact (IH _ _ _ _ _ _ _ _ _ _ _ _ _ l0 HI2 H).
    + injection H as <- <- <- <- <- _. apply evstep_refl.
Qed.
(* the rule: read the word, run the loop, write the word *)
Definition packV (fu : nat) (g : loopF) (an : fam -> N -> option fstate) (v : lmv) : smac := fun sc =>
  let '(_, Z) := sc in
  match vdec v with
  | Some (Fm, sm) =>
    if (famOKb Fm && (sm <=? lin3e0_fastphi.maxSNW Fm)%N &&
        list_nat_eqb (vDg v) (fst (phiv (vphi v) Fm sm)) && tail_eqb (vT v) (snd (phiv (vphi v) Fm sm)))%bool then
      match loop g fu Fm sm (an Fm sm) (vn v) (vR v) Z 0 with
      | (_, _, _, _, _, O) => None
      | (F', s', n', R', Z', S _) => let PS := phiFNH2 F' s' in Some ((outY (vL0 v) n' (fst PS) (snd PS) R', Z'), 0%N)
      end
    else None
  | None => None
  end.
Definition packM fu g an : smac := fun sc => match mklmvS (fst sc) with Some v => packV fu g an v sc | None => None end.
Lemma packM_sound I fu g an : LoopOK I g -> (forall F s, I F s (an F s)) -> SMSound (packM fu g an).
Proof.
  intros HG HA [c Z] [c' Z'] k. unfold packM, packV. cbn [fst].
  destruct (mklmvS c) as [v|] eqn:Ev; [|discriminate]. destruct (vdec v) as [[Fm sm]|] eqn:Ed; [|discriminate].
  destruct (famOKb Fm && _ && _ && _)%bool eqn:Eb; [|discriminate].
  destruct (loop g _ Fm sm (an Fm sm) (vn v) (vR v) Z 0) as [[[[[F' s'] n'] R'] Z1] [|st]] eqn:EL; [discriminate|].
  intro H. injection H as <- <- <-.
  destruct (mklmvS_spec _ _ Ev) as [Hm HX]. destruct (mklmv_den _ _ (HX (matI Z))) as [Hd _].
  destruct (mklmv_inv _ _ Hm) as (LL & RR & n & L0 & Dg & T & R0 & Ec & _ & _ & _ & Evv).
  assert (Hphi : vphi v = phiOpt (Some (Fm, sm))) by (rewrite Evv in Ed |- *; cbn in Ed |- *; rewrite Ed; reflexivity).
  rewrite Hphi, phiv_eq, lin3e1b_fastphi2.phiFNW2_eq in Eb.
  apply andb_prop in Eb as [Eb E4]. apply andb_prop in Eb as [Eb E3]. apply andb_prop in Eb as [HF Hs].
  apply famOKb_sound in HF. apply N.leb_le in Hs. rewrite lin3e0_fastphi.maxSNW_eq in Hs.
  apply list_nat_eqb_eq in E3. apply tail_eqb_eq in E4.
  assert (HXv : vX v = enc (vDg v)) by (rewrite Evv; reflexivity).
  pose proof (loop_sound I g HG _ Fm sm _ (vn v) (vR v) Z 0 F' s' n' R' Z1 (S st) (den (vL0 v) 0inf) (conj HF (conj Hs (HA Fm sm))) EL) as Hr.
  unfold runR in Hr. rewrite <- E3, <- E4, <- HXv in Hr. apply multistep_evstep_iff in Hr. destruct Hr as [t Ht].
  exists t. split; [lia|]. cbn [sden]. rewrite Hd, outY_eq, lm_out_app, lm_out_den, phiFNH2_eq, lin3e1b_fastphi2.phiFNW2_eq. exact Ht.
Qed.
Lemma packV_appL fu g an : LocalLS (packV fu g an).
Proof.
  intros v c c2 Z X. unfold packV, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem].
  destruct (vdec v) as [[Fm sm]|]; [|reflexivity]. destruct (_ && _)%bool; [|reflexivity].
  destruct (loop _ _ _ _ _ _ _ _ _) as [[[[[F' s'] n'] R'] Z1] [|st]]; [reflexivity|]. cbv zeta. rewrite !outY_eq. reflexivity.
Qed.
Lemma pack_sound I fu g an : LoopOK I g -> (forall F s, I F s (an F s)) -> LSound (liftSLvW2 (packV fu g an)).
Proof.
  intros HG HA x y k E. rewrite (liftSLvW2_eq (packV fu g an) (packV fu g an) x (fun _ _ => eq_refl)) in E.
  refine (liftSLv_sound (packV fu g an) (packM fu g an) (packM_sound I fu g an HG HA) _ (packV_appL fu g an) x y k E).
  intros c Z v H. unfold packM. cbn [fst]. rewrite H. reflexivity.
Qed.
Definition chainY : lsmac := liftSLvW2 (packV lin3s5_absorb.fuL chainS anaC).
Lemma chainY_sound : LSound chainY.
Proof. exact (pack_sound CInv _ _ _ chainS_sound anaC_ok). Qed.
Definition absY : lsmac := liftSLvW2 (packV lin3s5_absorb.fuL absS anaA).
Lemma absY_sound : LSound absY.
Proof. exact (pack_sound AInvO _ _ _ absS_sound anaA_ok). Qed.
End lin3zh_pack.
