(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk b2_to_s4_sim c1_to_s8_bor c4_to_e30_gen c4_to_r14_win c6_to_z09_h2 d25_to_s5_absorb
 d27_to_s14_ffast e0_to_e0_fastphi e1b_to_e1b_sim8 e47_to_s17_sim e4_to_s17_fast e50_to_e87_run m3_to_s6_dd r2_to_r6_sym r_to_t_count s14_to_zh_engine.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3z09_kern.
(* Counts of cells for jumps and crossings. *)
Import Lia Individual62 ES_v3 lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3s5_child lin3s7_blk lin3s7_cells lin3z09_word lin3z09_blkw List
 Arith NArith ZArith Bool ListNotations.
Lemma cellsD_mid A w : N.of_nat (cellsD (A ++ dg w ++ [0])%nat) = (N.of_nat (cellsD A) + 6 * N.of_nat (length w) + cellsW w + 3)%N.
Proof. rewrite !cellsD_app, !Nat2N.inj_add, cellsD_dg. cbn [cellsD]. lia. Qed.
Local Open Scope N_scope.
Definition cellsO (P : nat) (s : N) : N := cellO P s.
Lemma cellsO_eq P s : cellsO P s = N.of_nat (cellsD (phiOW P s)).
Proof.
  unfold cellsO, cellO, lin3e1b_fastphi2.phiONW2. cbv zeta. rewrite ofn_eq.
  destruct (s =? 0); [|destruct (s <=? lin3e0_fastphi.LpF P)]; rewrite cellY_eq, lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_eq;
    match goal with |- _ = N.of_nat (cellsD (2 :: ?d :: dg ?w ++ [0])%nat) =>
      change (2 :: d :: dg w ++ [0])%nat with ([2; d] ++ dg w ++ [0])%nat; rewrite (cellsD_mid [2; d]%nat w), blkN_length end; cbn [cellsD]; lia.
Qed.
Definition cellF (Fm : fam) (s : N) : N :=
  match Fm with
  | FE P T => 8 + 6 * ofn P + cellY P s + N.of_nat (tlen T)
  | FO P T => cellsO P s + N.of_nat (tlen T)
  | _ => N.of_nat (lin3s5_absorb.cellsQ (lin3e1b_fastphi2.phiFNW2 Fm s))
  end.
Lemma cellF_eq Fm s : cellF Fm s = N.of_nat (lin3s5_absorb.cellsQ (lin3e1b_fastphi2.phiFNW2 Fm s)).
Proof.
  destruct Fm as [P T|P T|P|P]; try reflexivity; unfold cellF, lin3s5_absorb.cellsQ; cbn [lin3e1b_fastphi2.phiFNW2 fst snd]; rewrite Nat2N.inj_add.
  all: first [rewrite cellsO_eq; reflexivity|idtac].
  all: unfold lin3e1b_fastphi2.phiENW2; rewrite ofn_eq, cellY_eq, lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_eq;
    change (2 :: dg (blkN P s) ++ [0])%nat with ([2] ++ dg (blkN P s) ++ [0])%nat;
    rewrite (cellsD_mid [2]%nat), blkN_length; cbn [cellsD]; lia.
Qed.

(* ---------- chain / absorb ---------- *)
Definition uY (Fm : fam) (s k c0 : N) : N := 3 * k + cellF Fm (s - k) - c0.
Definition usedWQY (Fm : fam) (s k : N) : N := uY Fm s k (cellF Fm s).
Lemma usedWQY_eq Fm s k : usedWQY Fm s k = lin3s5_vdesc.usedWQ Fm s k.
Proof. unfold usedWQY, uY, lin3s5_vdesc.usedWQ. rewrite !cellF_eq. reflexivity. Qed.

End lin3z09_kern.

Module lin3z09_win.
(* The fixed window check and the state update share the same value of U. *)
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3s7_child lin3s8_chain lin3r13_tlaw lin3r14_win lin3r14_train
 lin3s11_train.
Lemma train_state P rho Dv b p m :
 InvB P rho Dv b -> trainChk P (3*rho-Dv) b p m = true ->
 (1<=m<=p)%nat /\ exists k rho' Dv',
   fsRun P rho Dv b (regGaps p m) = Some (k,rho',Dv') /\
   regStateF P rho Dv b p m = (rho',Dv') /\ (3*k = gS2C p m+Dv-Dv'-bD b)%N.
Proof.
 intros B E.
 destruct (trainChk_sound _ _ _ _ _ _ B E) as (H & k & rho' & Dv' & T & HI & EU & EK).
 split;[exact H|]. exists k,rho',Dv'. split;[exact T|].
 exact (regStateF_ok _ _ _ _ p m _ _ _ HI EU EK).
Qed.
(* The guard differs between the two block families. Both then check the
   same gaps and use the same arithmetic state update. *)
Definition checkedTrain (a : bool) (F : fam) (f : fstate) (p m : nat) : option (N * fam * N * fstate) :=
 let '(_,xm,rho,Dv,b) := f in
 if (trainReady a F b) then
   if trainChk (fsP F) (3*rho-Dv) b p m then
     let '(rho',Dv') := regStateF (fsP F) rho Dv b p m in
     let F' := famSn m F in
     let LP' := lin3e0_fastphi.LpF (fsP F + m) in
     Some ((gS2C p m+Dv-Dv'-bD b)%N,F',trainValue a F' xm LP' rho',(LP',xm,rho',Dv',pDp))
   else None
 else None.
Definition trainStepY := checkedTrain false.
Definition trainStepAD F f p m := checkedTrain true F f (S p) (S m).

Theorem checkedTrain_sound a F s f p m M R inc F' s' f' l0 n :
 trainInv a F s f -> (m < M)%nat ->
 checkedTrain a F f p m = Some (inc,F',s',f') ->
 trainInv a F' s' f' /\
 trainCfg l0 (N.to_nat n) F s (trainTape a p M R) -[tm]->*
 trainCfg l0 (N.to_nat (n+inc)) F' s' (trainTape a (p-m) (M-m) R).
Proof.
 destruct f as [[[[LP xm] rho] Dv] b]. intros I L H.
 unfold checkedTrain in H. cbv zeta in H.
 destruct (trainReady a F b);[|discriminate].
 destruct (trainChk (fsP F) (3*rho-Dv) b p m) eqn:E;[|discriminate].
 pose proof I as (_ & _ & EL & _ & B & _). subst LP.
 destruct (train_state _ _ _ _ _ _ B E) as (P & k & rho' & Dv' & T & E1 & E2).
 rewrite E1, <- E2, lin3e0_fastphi.LpF_eq in H. injection H as <- <- <- <-.
 rewrite N2Nat.inj_add, (Nat.add_comm (N.to_nat n)).
 exact (train_walk a m p M R F s xm rho Dv b k rho' Dv' l0 _ I P L T).
Qed.
End lin3z09_win.

Module lin3z09_m9.
(* The return walk keeps both token trains packed. *)
Import lin3b2_rle lin3b2_sim lin3s11_tape lin3s14_ltape lin3s14_lmove.
Definition parseToksS := lin3s3_ret.parseStack (fun _ => true).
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
          Some ((((C, Lr2, S1, lin3b2_rle.pushm S0 2 (lin3s3_ret.retV Tk2 [])),
                  TReg (b + m - 1) m :: map TRun (lin3s3_ret.retV Tk1 (lin3b2_rle.pushm S0 (a - 2) Rr)) ++ Z), ZL2), 0%N)
        else None
      | _ => match Tk1 with
             | [] => None
             | _ => Some ((((C, Lr1, S1, lin3b2_rle.pushm S0 2 (lin3s3_ret.retV Tk1 (lin3b2_rle.pushm S0 (a - 2) Rr))), Z), ZL), 0%N)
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
  assert (HG : match Tk1 with [] => None | _ => Some ((((C, Lr1, S1, lin3b2_rle.pushm S0 2 (lin3s3_ret.retV Tk1 (lin3b2_rle.pushm S0 (a - 2) Rr))), Z), ZL), 0%N) end = Some (y, k) ->
    LB (sdenL (((C, LL, S1, (S0, a) :: Rr), Z), ZL)) (sdenL y) k).
  { destruct Tk1 as [|t Tk1]; [discriminate|]. intro H. apply some_pair in H. destruct H as [-> ->]. apply walkS_gen; [exact EL1|exact HF1|exact Ha]. }
  destruct Lr1 as [|r Lr1]; [|exact HG]. destruct ZL as [|[L|b m] ZL1]; try exact HG.
  destruct (Nat.leb_spec 1 m) as [Hm|]; [|discriminate].
  destruct ZL1 as [|[L2|b2 m2] ZL2].
  - intro H. apply some_pair in H. destruct H as [-> ->]. apply (walkS_node Tk1 b m [] [] [] LL []); auto; constructor.
  - destruct (parseToksS L2) as [T2 R2] eqn:E2. destruct (lin3s3_ret.parseStack_spec _ _ _ _ E2) as [EL2 HF2].
    intro H. apply some_pair in H. destruct H as [-> ->]. apply (walkS_node Tk1 b m T2 R2 ZL2 LL); auto. cbn [matL]. rewrite EL2, <- app_assoc. reflexivity.
  - intro H. apply some_pair in H. destruct H as [-> ->]. apply (walkS_node Tk1 b m [] [] (LTok b2 m2 :: ZL2) LL); auto; constructor.
Qed.
End lin3z09_m9.

Module lin3zh_pack.
(* the two packed rules of the run for long trains of blocks: 407 (chain, words ending in tE) and 437 (absorb, words ending in t1).
   Both are one loop over the blocks right of the word; a step passes one block by arithmetic on (length, position, defect), or a whole regular train.
   Any other block stops the loop: the script goes on there with the single rules. *)
Import lin3s21_fold lin3r13_tlaw lin3s7_blk lin3s8_bor lin3r_rules lin3r_round lin3t_round lin3k_phi
 lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s7_child lin3s7_cells lin3s8_chain lin3r14_win lin3r14_train lin3s10_lm lin3s11_tape lin3s11_frame
 lin3s11_train lin3s11_chain lin3s14_ltape lin3s14_lmove lin3e47_frame lin3z09_reg lin3z09_win.
Definition loopF : Type := fam -> N -> option fstate -> N -> list run -> list titem -> option sst.
(* one block, or the next item of the tape written out *)
(* The single-step guards remain stricter than the arithmetic rule.
   In particular the ordinary step requires more than eight zeros. *)
Definition blockS (a : bool) : loopF := fun F s f n R Z =>
  if len4 R then
    match f,R with
    | Some (LP,xm,rho,Dv,b), (S0,G)::(S1,m)::(S0,H)::R' =>
      if (m =? 6)%N && (if a then (4 <=? H)%N else (8 <? H)%N) && trainReady a F b then
        match fastStep8 (fsP F) rho Dv b (G+4*ahead a) with
        | Some (k,rho',Dv') =>
          let LP' := (4*LP+1)%N in
          Some (famS F, trainValue a (famS F) xm LP' rho', Some (LP',xm,rho',Dv',pDp),
                (n+3*k)%N, pushn S0 (H-4*ahead a) R', Z, 1%nat)
        | None => None
        end
      else None
    | _,_ => None end
  else
    match unfold1 Z with
    | Some (rs,Z1) => Some (F,s,f,n,R++rs,Z1,0%nat)
    | None => None end.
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
    else blockS false F s f n R Z
  | _, _ => blockS false F s f n R Z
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
      | None => blockS true F s a n R Z
      end
    else blockS true F s a n R Z
  | _, _, _ => blockS true F s a n R Z
  end.
Definition Inv (I : fam -> N -> option fstate -> Prop) (F : fam) (s : N) (f : option fstate) : Prop := famOK F /\ (s <= maxSN F)%N /\ I F s f.
Definition LoopOK (I : fam -> N -> option fstate -> Prop) (g : loopF) : Prop :=
  forall F s f n R Z F2 s2 f2 n2 R2 Z2 d l0, Inv I F s f -> g F s f n R Z = Some (F2, s2, f2, n2, R2, Z2, d) ->
  Inv I F2 s2 f2 /\ runR l0 F s n R Z -[tm]->* runR l0 F2 s2 n2 R2 Z2.
Lemma blockS_sound a : LoopOK (cacheInv a) (blockS a).
Proof.
  intros F s f n R Z F2 s2 f2 n2 R2 Z2 d l HI. unfold blockS. destruct (len4 R) eqn:L.
  - destruct f as [[[[[LP xm] rho] D] b]|]; [|discriminate].
    destruct R as [|[[] G] [|[[] m] [|[[] H] [|r R']]]]; try discriminate.
    destruct (_ && _)%bool eqn:B;[|discriminate].
    apply andb_prop in B as [B _]. apply andb_prop in B as [B HH].
    apply N.eqb_eq in B. subst m.
    assert (Room:(4*ahead a<=H)%N).
    { destruct a;cbn [ahead];[apply N.leb_le,HH|lia]. }
    destruct (fastStep8 (fsP F) rho D b (G+4*ahead a)) as [[[k rho'] D']|] eqn:E;[|discriminate].
    intro A. injection A as <- <- <- <- <- <- _.
    destruct (train_block a F s LP xm rho D b G H ((r::R')++matI Z) k rho' D' l
      (N.to_nat n) HI E Room) as [I W].
    split;[exact I|]. unfold runR. rewrite <- pushn_app by discriminate.
    rewrite N2Nat.inj_add, Nat.add_comm. exact W.
  - destruct (unfold1 Z) as [[rs Z1]|] eqn:E; [|discriminate].
    intro H. injection H as <- <- <- <- <- <- _.
    split; [exact HI|]. unfold runR. rewrite (unfold1_spec _ _ _ E), app_assoc. apply evstep_refl.
Qed.
Lemma chainS_sound : LoopOK (cacheInv false) chainS.
Proof.
  intros F s f n R Z F2 s2 f2 n2 R2 Z2 d l0 HI. pose proof HI as (HF & Hs & HC). unfold chainS.
  destruct Z as [|[r|p0 M] Z']; [apply blockS_sound; exact HI|apply blockS_sound; exact HI|].
  destruct R as [|[[] G] [|[[] six] [|r3 R3]]]; try (apply blockS_sound; exact HI).
  - destruct f as [f0|]; [|discriminate]. set (k := Nat.min (M - 1) (p0 - 1)).
    destruct (if Nat.leb 1 k then trainStepY F f0 p0 k else None) as [[[[inc F3] s3] f3]|] eqn:Et.
    + destruct (Nat.leb 1 k) eqn:Ek; [|discriminate].
      intro H. injection H as <- <- <- <- <- <- _. apply Nat.leb_le in Ek.
      exact (checkedTrain_sound false F s f0 p0 k M (matI Z') inc F3 s3 f3 l0 n HI
               ltac:(lia) Et).
    + destruct (unfold1 (TReg p0 M :: Z')) as [[rs Z1]|] eqn:E1; [|discriminate].
      destruct (unfold1 Z1) as [[rs2 Z2']|] eqn:E2; [|discriminate]. intro H. injection H as <- <- <- <- <- <- _.
      split; [exact HI|]. unfold runR. cbn [app].
      rewrite (unfold1_spec _ _ _ E1), (unfold1_spec _ _ _ E2), app_assoc. apply evstep_refl.
  - destruct ((six =? 6)%N && (G =? 6 * lin3e0_fastphi.LpF (S p0))%N)%bool eqn:Eb; [|apply blockS_sound; exact HI].
    apply andb_prop in Eb as [E6 EG]. apply N.eqb_eq in E6. apply N.eqb_eq in EG. rewrite lin3e0_fastphi.LpF_eq in EG. subst six G.
    intro H. injection H as <- <- <- <- <- <- _. split; [exact HI|]. unfold runR. cbn [app]. rewrite <- fold1_spec. apply evstep_refl.
Qed.
Lemma absS_sound : LoopOK (cacheInv true) absS.
Proof.
  intros F s a n R Z F2 s2 a2 n2 R2 Z2 d l0 HI. pose proof HI as (HF & Hs & HA). unfold absS.
  destruct Z as [|[r|p0 M] Z']; [apply blockS_sound; exact HI|apply blockS_sound; exact HI|].
  destruct R as [|[[] G] [|[[] six] [|r3 R3]]]; try (apply blockS_sound; exact HI).
  destruct a as [a0|]; [|apply blockS_sound; exact HI].
  destruct ((six =? 6)%N && (G + 4 =? 6 * lin3e0_fastphi.LpF (S p0))%N && Nat.leb 1 M)%bool eqn:Eb; [|apply blockS_sound; exact HI].
  cbv zeta. set (k := Nat.min (M - 1) p0).
  destruct (trainStepAD F a0 p0 k) as [[[[inc F3] s3] a3]|] eqn:Et; [|apply blockS_sound; exact HI].
  intro H. injection H as <- <- <- <- <- <- _.
  apply andb_prop in Eb as [Eb E1]. apply andb_prop in Eb as [E6 EG].
  apply N.eqb_eq in E6. apply N.eqb_eq in EG. apply Nat.leb_le in E1. subst six. rewrite lin3e0_fastphi.LpF_eq in EG.
  replace G with (6 * LpN (S p0) - 4)%N by lia.
  replace (M-k-1)%nat with (Nat.pred (M-k)) by lia.
  exact (checkedTrain_sound true F s a0 (S p0) (S k) (S M) (matI Z') inc F3 s3 a3 l0 n HI
           ltac:(lia) Et).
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
(* Read the exposed register once and run the loop with the same left
   continuation, including any packed tokens beyond the exposed runs. *)
Definition pack (fu : nat) (g : loopF) (an : fam -> N -> option fstate) : lsmac := fun x =>
  let '((c,Z),ZL) := x in
  match mklmv c with
  | Some v =>
    match vdec v with
    | Some (Fm,sm) =>
      if famOKb Fm && (sm <=? lin3e0_fastphi.maxSNW Fm)%N then
        let PS := lin3e1b_fastphi2.phiFNW2 Fm sm in
        if list_nat_eqb (vDg v) (fst PS) && tail_eqb (vT v) (snd PS) then
          match loop g fu Fm sm (an Fm sm) (vn v) (vR v) Z 0 with
          | (_, _, _, _, _, O) => None
          | (F',s',n',R',Z',S _) =>
            let PS' := lin3e1b_fastphi2.phiFNW2 F' s' in
            Some (((outY (vL0 v) n' (fst PS') (snd PS') R',Z'),ZL),0%N)
          end
        else None
      else None
    | None => None
    end
  | None => None
  end.
Lemma pack_sound I fu g an : LoopOK I g -> (forall F s, I F s (an F s)) -> LSound (pack fu g an).
Proof.
  intros HG HA [[c Z] ZL] y k. unfold pack.
  destruct (mklmv c) as [v|] eqn:Ev; [|discriminate]. destruct (vdec v) as [[Fm sm]|]; [|discriminate].
  destruct (famOKb Fm && _)%bool eqn:Bounds; [|discriminate]. apply andb_prop in Bounds as [HF Hs].
  cbv zeta. destruct (list_nat_eqb _ _ && _)%bool eqn:Eb; [|discriminate].
  rewrite lin3e1b_fastphi2.phiFNW2_eq in Eb. apply andb_prop in Eb as [E3 E4].
  destruct (loop g _ Fm sm (an Fm sm) (vn v) (vR v) Z 0) as [[[[[F' s'] n'] R'] Z1] [|st]] eqn:EL; [discriminate|].
  intro H. injection H as <- <-.
  apply famOKb_sound in HF. apply N.leb_le in Hs. rewrite lin3e0_fastphi.maxSNW_eq in Hs.
  apply list_nat_eqb_eq in E3. apply tail_eqb_eq in E4.
  pose proof (loop_sound I g HG _ Fm sm _ (vn v) (vR v) Z 0 F' s' n' R' Z1 (S st) (den (vL0 v ++ matL ZL) 0inf) (conj HF (conj Hs (HA Fm sm))) EL) as Hr.
  unfold runR in Hr. rewrite <- E3, <- E4 in Hr. apply multistep_evstep_iff in Hr. destruct Hr as [t Ht].
  exists t. split; [lia|]. cbn [sdenL]. unfold sden.
  rewrite (readV_frame _ _ _ _ Ev), outY_eq, <- lin3s15_child.lm_out_appL, lm_out_app, lm_out_den.
  rewrite lin3e1b_fastphi2.phiFNW2_eq. exact Ht.
Qed.
Definition chainY : lsmac := pack lin3s5_absorb.fuL chainS (readTrain false).
Lemma chainY_sound : LSound chainY.
Proof. exact (pack_sound _ _ _ _ chainS_sound (readTrain_ok false)). Qed.
Definition absY : lsmac := pack lin3s5_absorb.fuL absS (readTrain true).
Lemma absY_sound : LSound absY.
Proof. exact (pack_sound _ _ _ _ absS_sound (readTrain_ok true)). Qed.
End lin3zh_pack.
