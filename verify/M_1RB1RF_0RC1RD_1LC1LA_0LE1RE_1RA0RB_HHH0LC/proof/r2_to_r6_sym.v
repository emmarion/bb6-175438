(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Export b2_to_d1_level2.
From L3 Require Import b2_to_s3_walk d18_to_d26_hand e0_to_e0_fastphi e1b_to_e1b_sim8 r_to_t_count.
From L3 Require lin3d38_level0.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3s11_tape.
Import lin3b2_rle lin3b2_sim lin3b1_jump.
Inductive titem : Type :=
  | TRun (r : run)
  | TReg (p0 M : nat).
Fixpoint regRuns (p0 M : nat) : list run :=
  match M with
  | O => []
  | S M' => (S0, (6 * LpN p0)%N) :: (S1, 6%N) :: regRuns (Nat.pred p0) M'
  end.
Fixpoint matI (Z : list titem) : list run :=
  match Z with
  | [] => []
  | TRun r :: Z' => r :: matI Z'
  | TReg p0 M :: Z' => regRuns p0 M ++ matI Z'
  end.
Definition scfg : Type := (rcfg * list titem)%type.
Definition appR (c : rcfg) (X : list run) : rcfg := let '(q, LL, s, RR) := c in (q, LL, s, RR ++ X).
Definition sden (c : scfg) : Q * tape := let '(c0, Z) := c in denote (appR c0 (matI Z)).
Theorem sden_eq q LL s RR Z :
  sden ((q, LL, s, RR), Z) = (q, (den LL 0inf, s, den RR (den (matI Z) 0inf))).
Proof. cbn [sden appR]. rewrite denote_eq, den_app. reflexivity. Qed.
Theorem sden_nil c : sden (c, []) = denote c.
Proof. destruct c as [[[q LL] s] RR]. cbn [sden appR matI]. rewrite app_nil_r. reflexivity. Qed.
Fixpoint trainS (p0 M : nat) (z : side) : side :=
  match M with
  | O => z
  | S M' => [S0]^^(N.to_nat (6 * LpN p0)) *> [S1]^^6 *> trainS (Nat.pred p0) M' z
  end.
Theorem regRuns_den p0 M z : den (regRuns p0 M) z = trainS p0 M z.
Proof.
  revert p0. induction M as [|M IH]; intro p0; [reflexivity|].
  cbn [regRuns den trainS]. rewrite IH. reflexivity.
Qed.
Theorem gap_pow q : (6 * LpN q + 2 = 2 ^ N.of_nat (2 * q + 3))%N.
Proof.
  pose proof (lin3e0_fastphi.LpN_q q) as H.
  replace (N.of_nat (2 * q + 3)) with (1 + 2 * N.of_nat (S q))%N by lia.
  rewrite N.pow_add_r, N.pow_mul_r. change (2 ^ 2)%N with 4%N. lia.
Qed.
Definition unfold1 (Z : list titem) : option (list run * list titem) :=
  match Z with
  | [] => None
  | TRun r :: Z' => Some ([r], Z')
  | TReg _ O :: Z' => Some ([], Z')
  | TReg p0 (S M) :: Z' =>
    Some ([(S0, (6 * LpN p0)%N); (S1, 6%N)], match M with O => Z' | _ => TReg (Nat.pred p0) M :: Z' end)
  end.
Theorem unfold1_spec Z rs Z' : unfold1 Z = Some (rs, Z') -> matI Z = rs ++ matI Z'.
Proof.
  destruct Z as [|[r|p0 [|M]] Z]; cbn [unfold1]; intro H; try discriminate; injection H as <- <-; [reflexivity..|].
  destruct M as [|M]; reflexivity.
Qed.
Theorem fold1_spec p0 M Z :
  (S0, (6 * LpN (S p0))%N) :: (S1, 6%N) :: matI (TReg p0 M :: Z) = matI (TReg (S p0) (S M) :: Z).
Proof. reflexivity. Qed.
End lin3s11_tape.

Module lin3s14_ltape.
Import lin3r_round lin3b1_jump lin3b2_rle lin3b2_sim lin3s3_ret lin3s11_tape.
Definition tok (q : nat) : N := N.shiftl 1 (N.of_nat (2 * q + 3)).
Lemma tok_eq q : tok q = (6 * LpN q + 2)%N.
Proof. unfold tok. rewrite N.shiftl_1_l. symmetry. apply gap_pow. Qed.
Fixpoint toksN (a m : nat) : list N :=
  match m with O => [] | S m' => 2%N :: tok a :: toksN (S a) m' end.
Lemma toksN_add m1 : forall a m2, toksN a (m1 + m2) = toksN a m1 ++ toksN (a + m1) m2.
Proof.
  induction m1 as [|m1 IH]; intros a m2; cbn [toksN Nat.add app]; [rewrite Nat.add_0_r; reflexivity|].
  rewrite IH. replace (S a + m1)%nat with (a + S m1)%nat by lia. reflexivity.
Qed.
Lemma toksN_ge2 a m : Forall (le 2) (map N.to_nat (toksN a m)).
Proof.
  revert a. induction m as [|m IH]; intro a; cbn [toksN map]; [constructor|].
  constructor; [cbn; lia|]. constructor; [|apply IH].
  rewrite tok_eq. lia.
Qed.
Lemma stackN_app T1 T2 : stackN (T1 ++ T2) = stackN T1 ++ stackN T2.
Proof. induction T1 as [|t T1 IH]; [reflexivity|]. cbn [app stackN]. rewrite IH. reflexivity. Qed.
Inductive litem : Type :=
  | LRuns (l : list run)
  | LTok (a m : nat).
Fixpoint matL (ZL : list litem) : list run :=
  match ZL with
  | [] => []
  | LRuns l :: ZL' => l ++ matL ZL'
  | LTok a m :: ZL' => stackN (toksN a m) ++ matL ZL'
  end.
Definition appL (c : rcfg) (X : list run) : rcfg := let '(q, LL, s, RR) := c in (q, LL ++ X, s, RR).
Definition lscfg : Type := (scfg * list litem)%type.
Definition sdenL (c : lscfg) : Q * tape := let '((c0, Z), ZL) := c in sden (appL c0 (matL ZL), Z).
Theorem sdenL_eq q LL s RR Z ZL :
  sdenL (((q, LL, s, RR), Z), ZL) = (q, (den LL (den (matL ZL) 0inf), s, den RR (den (matI Z) 0inf))).
Proof. cbn [sdenL appL]. rewrite sden_eq, den_app. reflexivity. Qed.
Theorem sdenL_nil c Z : sdenL ((c, Z), []) = sden (c, Z).
Proof. destruct c as [[[q LL] s] RR]. cbn [sdenL appL matL]. rewrite app_nil_r. reflexivity. Qed.
Lemma retV_app T1 : forall T2 V, retV (T1 ++ T2) V = retV T2 (retV T1 V).
Proof. induction T1 as [|t T1 IH]; intros T2 V; [reflexivity|]. cbn [app retV]. apply IH. Qed.
(* Returning the token stack reconstructs the register, run for run. *)
Theorem retV_toks m : forall a, retV (toksN a m) [] = regRuns (a + m - 1) m.
Proof.
  induction m as [|m IH]; intro a; [reflexivity|].
  replace (S m) with (m+1) at 1 by lia. rewrite toksN_add,retV_app,IH.
  replace (a + S m - 1) with (a+m) by lia.
  cbn [toksN retV regRuns]. rewrite tok_eq.
  replace (6 * LpN (a+m) + 2 - 2)%N with (6 * LpN (a+m))%N by lia.
  replace (a+m-1) with (Nat.pred (a+m)) by lia.
  assert (P:(1<=LpN (a+m))%N) by (generalize (a+m);intros [|q];cbn [LpN];lia).
  destruct (6 * LpN (a+m))%N eqn:E;[lia|]. destruct m;reflexivity.
Qed.
End lin3s14_ltape.

Module lin3s3_vdesc.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3c1_entry lin3s3_ret.
Definition XV (p s : nat) : list rt := enc (fst (phiVO p s)).
Definition TV (p s : nat) : tailT := snd (phiVO p s).
Definition fzVw (P : nat) : list rt := enc (dg (removelast (blk P (Lp P - 1))) ++ [phi_ (last (blk P (Lp P - 1)) pA)]).
Lemma vsplit_core p : 1 <= p -> exists Y,
  fzVw (S p) = T1 :: Y /\
  enc (fst (endF (FVO (S p)))) = T1 :: T0 :: T1 :: Y /\
  Tp :: T1 :: Y = XV p (2 * Lp p - 1) /\
  vtail (blk (S p) (Lp (S p) - 1)) = TV p (2 * Lp p - 1) /\
  snd (endF (FVO (S p))) = TV p (2 * Lp p - 1).
Proof.
 intro Hp. pose proof (Lp_ge5 p Hp) as H5.
 assert (EB : blk (S p) (Lp (S p) - 1) = pA :: blk p (Lp p - 2)).
 { cbn [Lp]. replace (4 * Lp p + 1 - 1) with (4 * Lp p) by lia.
   rewrite (blkS_A p) by lia. f_equal. f_equal. lia. }
 destruct (blk_split p (Lp p - 2) Hp) as (w & x & Hw).
 exists (T0 :: enc (dg w ++ [phi_ x])).
 unfold fzVw, endF, XV, TV, phiVO, phiVO_hw. cbn [fst snd].
 replace (2 * Lp p - 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
 replace (2 * Lp p - 1 <=? Lp p) with false by (symmetry; apply Nat.leb_gt; lia).
 replace (2 * Lp p - 1 - Lp p - 1) with (Lp p - 2) by lia.
 cbn [fst snd]. rewrite EB, Hw.
 replace (pA :: w ++ [x]) with ((pA :: w) ++ [x]) by reflexivity.
 rewrite removelast_snoc, last_snoc.
 split; [|split; [|split; [|split]]].
 - cbn [dg pdig app enc dt repeat]. reflexivity.
 - cbn [dg pdig app enc dt repeat]. reflexivity.
 - unfold vbody. rewrite removelast_snoc, last_snoc. reflexivity.
 - unfold vtail. rewrite !last_snoc. reflexivity.
 - cbn [Nat.eqb snd]. unfold vtail. rewrite !last_snoc. reflexivity.
Qed.
(* Both registers shed T1,T0,T1 in front of a common suffix W and
   resume at Tp,T1,W. The two words differ in length by six cells. *)
Definition shed_head F X T := exists W,
  enc (fst (endF F)) = T1 :: T0 :: T1 :: W /\ Tp :: T1 :: W = X /\ snd (endF F) = T.
Lemma vshed_out_split p : 1 <= p ->
  shed_head (FVO (S p)) (XV p (2 * Lp p - 1)) (TV p (2 * Lp p - 1)).
Proof.
 intros Hp. destruct (vsplit_core p Hp) as (Y & _ & E1 & E2 & _ & E3). exists Y. exact (conj E1 (conj E2 E3)).
Qed.
Lemma ms_of_progress c c' : c -[tm]->+ c' -> exists t, c -[tm]->> t / c'.
Proof. intro H. apply progress_evstep in H. apply multistep_evstep_iff in H. exact H. Qed.
Lemma shed_O q T : 2 <= q ->
  shed_head (FO q T) (enc (phiO (q-1) (2 * Lp (q-1) - 1))) T.
Proof.
  intro H. destruct (shed_out_split (q-1)) as (W & A & B).
  replace (S (q-1)) with q in A by lia. exists W. exact (conj A (conj B eq_refl)).
Qed.
(* Each of the s rounds contributes three cells after accounting for
   the length change. The two final rounds and the shed add 3+3+6. *)
Theorem shed_balance F s X T Y T' c : famOK F -> s <= maxS F ->
  shed_head F X T -> roundT X T = Some (Y,T',c) ->
  usedF F s s + usedEnd F + c + cellsF F s = 3 * s + 12 + (rl Y + tlen T').
Proof.
  intros HF Hs (W & E & <- & <-) H.
  pose proof (usedF_eq F s s HF Hs (le_n _)) as U. rewrite Nat.sub_diag in U.
  destruct (phiF_end F HF) as [e He]. pose proof (roundT_c _ _ _ _ _ He) as A. fold (usedEnd F) in A.
  pose proof (roundT_cells _ _ _ _ _ He) as B. rewrite E in B.
  pose proof (roundT_cells _ _ _ _ _ H) as C. cbn [rl rtl] in B, C.
  unfold cellsF, encF in *. cbn [fst snd] in *. lia.
Qed.
Theorem shed_steps F s n G l r X T Y T' c : famOK F -> s <= maxS F ->
  shed_head F X T -> roundT X T = Some (Y,T',c) -> usedF F s s + usedEnd F + c <= G ->
  exists t, S s <= t /\
  cfgR l n (enc (fst (phiF F s))) (tc (snd (phiF F s)) *> [S0]^^G *> r) -[tm]->> t /
  cfgR (ls l [2; 6 + 3 * s + n]) 2 Y (tc T' *> [S0]^^(G - (usedF F s s + usedEnd F + c)) *> r).
Proof.
  intros HF Hs (W & E & <- & <-) H HG. set (g := G - (usedF F s s + usedEnd F + c)).
  destruct (phi_life_end F s (c + g) l n r HF Hs) as (t1 & Ht & H1).
  destruct (ms_of_progress _ _ (shedT_sound l (3 * S s + n) W Y _ T' c ([S0]^^g *> r) H)) as [t2 H2].
  exists (t1 + t2). split; [lia|].
  replace G with (usedF F s s + usedEnd F + (c + g)) at 1 by (unfold g; lia).
  eapply multistep_trans; [exact H1|]. rewrite zeros_add, E.
  rewrite lin3d26_debris.shed_base_ls in H2.
  replace (3 + (3 * S s + n)) with (6 + 3 * s + n) in H2 by lia. exact H2.
Qed.
Lemma fresh_O p T : T = tE \/ T = t1 -> exists c,
  roundT (enc (phiO p (2 * Lp p - 1))) T = Some (enc (phiO p (2 * Lp p - 2)), T, c).
Proof.
  intro HT. pose proof (Lp_pos p).
  replace (2 * Lp p - 2) with (2 * Lp p - 1 - 1) by lia. apply conjO; [exact HT|lia].
Qed.
Lemma fresh_V p : 1 <= p -> exists c,
  roundT (XV p (2 * Lp p - 1)) (TV p (2 * Lp p - 1)) = Some (XV p (2 * Lp p - 2), TV p (2 * Lp p - 2), c).
Proof.
  intro Hp. pose proof (Lp_pos p).
  replace (2 * Lp p - 2) with (2 * Lp p - 1 - 1) by lia. apply conjVO; lia.
Qed.
Theorem vstep p s0 l0 n : 1 <= p -> s0 <= 2 * Lp (S p) ->
  exists t, S s0 <= t /\
  cfgR l0 n (XV (S p) s0) (tc (TV (S p) s0) *> 0inf) -[tm]->> t /
  cfgR (ls l0 [2; 6 + 3 * s0 + n]) 2 (XV p (2 * Lp p - 2)) (tc (TV p (2 * Lp p - 2)) *> 0inf).
Proof.
  intros Hp Hs. destruct (fresh_V p Hp) as [c Hc].
  set (F := FVO (S p)). assert (HF : famOK F) by (unfold F; cbn; lia).
  destruct (shed_steps F s0 n _ l0 0inf _ _ _ _ _ HF Hs (vshed_out_split p Hp) Hc (le_n _)) as (t & Ht & R).
  rewrite !zeros_inf in R. exists t. split; assumption.
Qed.
Definition vKN p k := lin3s14_ltape.toksN (S p) k.
Lemma vKN_snoc k p : vKN p (S k) = vKN p k ++ [2%N; lin3s14_ltape.tok (S (p + k))].
Proof. unfold vKN. replace (S k) with (k+1) by lia. rewrite lin3s14_ltape.toksN_add. reflexivity. Qed.
Lemma tok_nat q : N.to_nat (lin3s14_ltape.tok q) = 6 + 3 * (2 * Lp q - 2) + 2.
Proof. rewrite lin3s14_ltape.tok_eq, LpN_eq. pose proof (Lp_pos q). lia. Qed.
Definition ls_app4 := lin3w_wipe.ls_append.
Theorem vdesc k : forall p s0 l0 n, 1 <= p -> s0 <= 2 * Lp (S (p + k)) ->
  exists t, S s0 <= t /\
  cfgR l0 n (XV (S (p + k)) s0) (tc (TV (S (p + k)) s0) *> 0inf) -[tm]->> t /
  cfgR (ls l0 (map N.to_nat (vKN p k) ++ [2; 6 + 3 * s0 + n])) 2
       (XV p (2 * Lp p - 2)) (tc (TV p (2 * Lp p - 2)) *> 0inf).
Proof.
  induction k as [|k IH]; intros p s0 l0 n Hp Hs.
  - rewrite Nat.add_0_r in *. cbn [vKN map app]. exact (vstep p s0 l0 n Hp Hs).
  - replace (S (p + S k)) with (S (S (p + k))) in * by lia.
    destruct (vstep (S (p + k)) s0 l0 n ltac:(lia) Hs) as (t1 & Ht1 & H1).
    destruct (IH p (2 * Lp (S (p + k)) - 2) (ls l0 [2; 6 + 3 * s0 + n]) 2 Hp ltac:(lia)) as (t2 & _ & H2).
    exists (t1 + t2). split; [lia|]. eapply multistep_trans; [exact H1|].
    rewrite vKN_snoc, map_app. cbn [map]. rewrite tok_nat.
    change (N.to_nat 2) with 2.
    rewrite <- app_assoc, ls_app4. cbn [app]. rewrite ls_app4 in H2.
    replace (ls (ls l0 [2; 6 + 3 * s0 + n]) [2; 6 + 3 * (2 * Lp (S (p + k)) - 2) + 2])
      with (ls l0 ([2; 6 + 3 * (2 * Lp (S (p + k)) - 2) + 2] ++ [2; 6 + 3 * s0 + n]))
      by (rewrite ls_app4; reflexivity).
    cbn [app] in *. exact H2.
Qed.
Definition vfin : nat := 1.
Definition XVfin : list rt := Eval vm_compute in XV vfin (2 * Lp vfin - 2).
Definition TVfin : tailT := Eval vm_compute in TV vfin (2 * Lp vfin - 2).
Lemma XVfin_eq : XV vfin (2 * Lp vfin - 2) = XVfin. Proof. vm_compute. reflexivity. Qed.
Lemma TVfin_eq : TV vfin (2 * Lp vfin - 2) = TVfin. Proof. vm_compute. reflexivity. Qed.
End lin3s3_vdesc.

Module lin3s3_fdesc.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3c1_entry lin3s3_ret.
Import lin3s3_vdesc.
Theorem fstep q T s n G l0 r Y' T' c : T = tE \/ T = t1 -> 2 <= q -> s <= 2 * Lp q ->
  roundT (enc (phiO (q - 1) (2 * Lp (q - 1) - 1))) T = Some (Y', T', c) ->
  usedF (FO q T) s s + usedEnd (FO q T) + c <= G ->
  Y' = enc (phiO (q - 1) (2 * Lp (q - 1) - 2)) /\ T' = T /\
  cfgR l0 n (enc (phiO q s)) (tc T *> [S0]^^G *> r) -[tm]->*
  cfgR (ls l0 [2; 6 + 3 * s + n]) 2 (enc (phiO (q - 1) (2 * Lp (q - 1) - 2)))
       (tc T *> [S0]^^(G - (usedF (FO q T) s s + usedEnd (FO q T) + c)) *> r).
Proof.
  intros HT Hq Hs HR HG.
  destruct (fresh_O (q-1) T HT) as [c0 E]. rewrite HR in E. injection E as -> -> <-.
  split; [reflexivity|]. split; [reflexivity|].
  destruct (shed_steps (FO q T) s n G l0 r _ _ _ _ _ HT Hs (shed_O q T Hq) HR HG) as (t & _ & R).
  exact (without_counter _ _ _ _ R).
Qed.
Definition phiOF (q : nat) (x : N) : list nat := lin3e1b_fastphi2.phiONW2 q x.
Lemma phiOF_eq q x : phiOF q (N.of_nat x) = phiO q x.
Proof.
  unfold phiOF. pose proof (lin3e1b_fastphi2.phiFNW2_eq (FO q tE) (N.of_nat x)) as E.
  rewrite phiFN_eq in E. cbn [lin3e1b_fastphi2.phiFNW2 phiF] in E. injection E as E. exact E.
Qed.
Definition usedEndF (q : nat) (T : tailT) : nat :=
  cdiff (enc (phiOF q 0)) T (enc (1 :: 0 :: dg (blkFast q (lin3e0_fastphi.LpF q - 1)) ++ [0])%nat) T.
Lemma usedEndF_eq q T : usedEndF q T = usedEnd (FO q T).
Proof.
  unfold usedEndF, usedEnd. cbn [phiF endF fst snd].
  change 0%N with (N.of_nat 0). rewrite phiOF_eq.
  rewrite blkFast_eq, lin3e0_fastphi.LpF_eq, LpN_eq. pose proof (Lp_pos q).
  replace (N.of_nat (Lp q) - 1)%N with (N.of_nat (Lp q - 1)) by lia. rewrite blkN_eq. reflexivity.
Qed.
Definition flevel (q : nat) (T : tailT) (s G : N) : option N :=
  match roundT (enc (phiOF (q - 1) (2 * lin3e0_fastphi.LpF (q - 1) - 1))) T with
  | Some (_, _, c) =>
    let b := (usedFN (FO q T) s s + N.of_nat (usedEndF q T) + N.of_nat c)%N in
    if (b <=? G)%N then Some b else None
  | None => None
  end.
Lemma flevel_spec q T s G b l0 n r : T = tE \/ T = t1 -> 2 <= q -> (s <= 2 * LpN q)%N ->
  flevel q T s G = Some b -> (b <= G)%N /\
  cfgR l0 n (enc (phiO q (N.to_nat s))) (tc T *> [S0]^^(N.to_nat G) *> r) -[tm]->*
  cfgR (ls l0 [2; 6 + 3 * N.to_nat s + n]) 2 (enc (phiO (q - 1) (2 * Lp (q - 1) - 2)))
       (tc T *> [S0]^^(N.to_nat (G - b)) *> r).
Proof.
  intros HT Hq Hs H. unfold flevel in H.
  assert (EX : phiOF (q - 1) (2 * lin3e0_fastphi.LpF (q - 1) - 1) = phiO (q - 1) (2 * Lp (q - 1) - 1)).
  { rewrite lin3e0_fastphi.LpF_eq, LpN_eq.
    replace (2 * N.of_nat (Lp (q - 1)) - 1)%N with (N.of_nat (2 * Lp (q - 1) - 1)) by lia. apply phiOF_eq. }
  rewrite EX in H.
  destruct (roundT (enc (phiO (q - 1) (2 * Lp (q - 1) - 1))) T) as [[[Y' T'] c]|] eqn:ER; [|discriminate].
  destruct (N.leb_spec (usedFN (FO q T) s s + N.of_nat (usedEndF q T) + N.of_nat c) G) as [Hb|]; [|discriminate].
  injection H as <-. split; [exact Hb|].
  rewrite LpN_eq in Hs.
  pose proof (usedFN_eq (FO q T) (N.to_nat s) (N.to_nat s)) as EU. rewrite N2Nat.id in EU.
  rewrite EU, usedEndF_eq in Hb |- *.
  destruct (fstep q T (N.to_nat s) n (N.to_nat G) l0 r Y' T' c HT Hq ltac:(lia) ER ltac:(lia)) as (_ & _ & Hrun).
  replace (N.to_nat (G - (N.of_nat (usedF (FO q T) (N.to_nat s) (N.to_nat s)) + N.of_nat (usedEnd (FO q T)) + N.of_nat c)))
    with (N.to_nat G - (usedF (FO q T) (N.to_nat s) (N.to_nat s) + usedEnd (FO q T) + c)) by lia.
  exact Hrun.
Qed.
End lin3s3_fdesc.

Module lin3r2_halt.
Import lin3r_rules.
End lin3r2_halt.

Module lin3r6_sym.
Import lin3r_rules lin3r_round lin3b2_rle lin3s3_ret lin3r2_halt.
Record env := mkEnv { ex : nat -> N; eG : nat -> list N; eT : nat -> list N }.
Definition trainToks (G : list N) : list N := flat_map (fun g => [2%N; g]) G.
Notation imgS := returned.
Fixpoint imgR (H : list N) (d : N) (r : side) : side :=
  match H with [] => r | h :: H' => [0]^^(N.to_nat (h - 2 - d)) *> [1]^^6 *> imgR H' 0 r end.
Record bnds := mkB { bx : list (nat * N); bg : list (nat * N); bt : list nat }.
Definition wfE (Bd : bnds) (e : env) : Prop :=
  Forall (fun p => (snd p <= ex e (fst p))%N) (bx Bd) /\
  Forall (fun p => eG e (fst p) <> [] /\ Forall (fun g => (snd p <= g)%N) (eG e (fst p))) (bg Bd) /\
  Forall (fun v => Forall (fun t => (2 <= t)%N) (eT e v)) (bt Bd).
Fixpoint lookupB (LI : list (nat * N)) (v : nat) : option N :=
  match LI with [] => None | (w, b) :: LI' => if Nat.eqb w v then Some b else lookupB LI' v end.
Lemma lookupB_In LI v b : lookupB LI v = Some b -> In (v, b) LI.
Proof.
  induction LI as [|[w c] LI IH]; cbn [lookupB]; [discriminate|].
  destruct (Nat.eqb_spec w v) as [->|]; intro H; [injection H as ->; left; reflexivity|right; auto].
Qed.
Lemma wf_x Bd e v b : wfE Bd e -> lookupB (bx Bd) v = Some b -> (b <= ex e v)%N.
Proof.
  intros [H _] Hl. apply lookupB_In in Hl. rewrite Forall_forall in H. exact (H _ Hl).
Qed.
Lemma wf_g Bd e v b : wfE Bd e -> lookupB (bg Bd) v = Some b -> eG e v <> [] /\ Forall (fun g => (b <= g)%N) (eG e v).
Proof.
  intros [_ [H _]] Hl. apply lookupB_In in Hl. rewrite Forall_forall in H. exact (H _ Hl).
Qed.
Lemma wf_t Bd e v : wfE Bd e -> existsb (Nat.eqb v) (bt Bd) = true -> Forall (fun t => (2 <= t)%N) (eT e v).
Proof.
  intros [_ [_ H]] Hl. apply existsb_exists in Hl. destruct Hl as [w [Hw Ew]].
  apply Nat.eqb_eq in Ew. subst w. rewrite Forall_forall in H. exact (H _ Hw).
Qed.
Lemma lpow2 (b : Sym) n (r : side) : 2 <= n -> [b]^^n *> r = [b; b] *> [b]^^(n - 2) *> r.
Proof. intro H. replace n with (S (S (n - 2))) at 1 by lia. reflexivity. Qed.
Lemma imgR_peek H d r lb : H <> [] -> Forall (fun g => (lb <= g)%N) H -> (d + 7 <= lb)%N ->
  imgR H d r = [S0; S0] *> imgR H (d + 2) r.
Proof.
  intros HH HF Hd. destruct H as [|h H']; [congruence|]. inversion HF; subst. cbn [imgR].
  rewrite (lpow2 S0 (N.to_nat (h - 2 - d))) by lia.
  replace (N.to_nat (h - 2 - d) - 2) with (N.to_nat (h - 2 - (d + 2))) by lia. reflexivity.
Qed.
Lemma imgS_app Ai Bd r : imgS (Ai ++ Bd) r = imgS Bd (imgS Ai r).
Proof. exact (returned_app Ai Bd r). Qed.
Definition walk_sym := walk_return.
Lemma ls_cons1 l t K : ls l (t :: K) = [S0] *> [S1]^^t *> ls l K.
Proof.
  pose proof (stackN_den [N.of_nat t] [] (ls l K)) as H. cbn [stackN app den map] in H.
  rewrite Nat2N.id in H. cbn [ls] in H |- *. rewrite <- H. reflexivity.
Qed.
Definition ls_app6 := ls_app3.
Lemma imgS_train G r : imgS (map N.to_nat (trainToks G)) r = imgR (rev G) 0 r.
Proof.
  induction G as [|g G IH] using rev_ind; [reflexivity|].
  unfold trainToks. rewrite flat_map_app, map_app, imgS_app. fold (trainToks G). rewrite IH.
  rewrite rev_app_distr. cbn [rev app flat_map map imgS imgR returned].
  replace (N.to_nat (g - 2 - 0)) with (N.to_nat g - 2) by lia.
  reflexivity.
Qed.
End lin3r6_sym.
