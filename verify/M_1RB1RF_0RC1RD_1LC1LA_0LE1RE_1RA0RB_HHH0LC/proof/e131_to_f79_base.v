(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d18_to_d26_hand e126_to_e402_gate e17_to_e54_endl e111_conv_to_int e93_to_e191_boundary.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.


Module lin3f79_pot.
Import lin3e17_any lin3e82_word lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque p4 lval.
Definition ivS (s:sst) : Z := let '(_,_,_,Iv) := s in Iv.
Definition szS (s:sst) : nat := let '(_,_,q,_) := s in q.
Definition rho (s:sst) : nat := let '(k,Hd,q,_) := s in (2*q+length Hd+(if isV k then 0 else 2))%nat.
Definition Phi (s:sst) : Z := 16384*2^(Z.of_nat (rho s)).
Definition Law (s:sst) (len:nat) (s':sst) : Prop := 16*ivS s'+Z.of_nat len<=16*ivS s+Phi s'-Phi s.
Lemma phi_ge s : 16384*p4 (szS s)<=Phi s.
Proof.
 destruct s as [[[k Hd] q] Iv]. unfold Phi. cbn [szS rho].
 assert (p4 q<=2^Z.of_nat (2*q+length Hd+(if isV k then 0 else 2))).
 { rewrite p4_eq. change 4 with (2^2). rewrite <-Z.pow_mul_r by lia. apply Z.pow_le_mono_r;lia. }
 lia.
Qed.
Lemma phi_le k Hd q Iv : hok Hd=true -> Phi (k,Hd,q,Iv)<=131072*p4 q.
Proof.
 intro HH. unfold Phi. cbn [rho].
 assert (E:2^Z.of_nat (2*q+length Hd+(if isV k then 0 else 2))<=2^(2*Z.of_nat q+3)).
 { apply Z.pow_le_mono_r;[lia|]. destruct Hd as [|a [|c t]];[| |discriminate HH];cbn [length];destruct (isV k);lia. }
 rewrite Z.pow_add_r,Z.pow_mul_r,<-p4_eq in E by lia. change (2^3) with 8 in E. lia.
Qed.
Lemma phi_step s s' : (rho s+1<=rho s')%nat -> 2*Phi s<=Phi s'.
Proof.
 intro H. unfold Phi.
 assert (2*2^Z.of_nat (rho s)<=2^Z.of_nat (rho s')).
 { rewrite <-Z.pow_succ_r by lia. apply Z.pow_le_mono_r;lia. }
 lia.
Qed.
Lemma law_key s s' c : (rho s+1<=rho s')%nat -> 16*ivS s'+c-16*ivS s<=16384*p4 (szS s) ->
 16*ivS s'+c<=16*ivS s+Phi s'-Phi s.
Proof. intros H A. pose proof (phi_step s s' H). pose proof (phi_ge s). lia. Qed.
Lemma rep_up k Hd q Iv W G : Rep (k,Hd,q,Iv) W G -> hok Hd=true /\ Iv<=4*p4 q.
Proof.
 intros (Hne & LW & HH & HE). split;[exact HH|].
 pose proof (lin3c1_entry.Ew_ub W) as U. unfold Eh in HE. rewrite LW in *. rewrite p4_eq.
 rewrite (p4S q) in *. assert (0<4^Z.of_nat q) by (apply Z.pow_pos_nonneg;lia).
 assert (0<=hv Hd) by (destruct Hd as [|a [|b t]];cbn [hv];lia).
 assert (0<=hv Hd*(4*4^Z.of_nat q)) by nia. lia.
Qed.
Lemma low_iv Hd q Iv : hok Hd=true -> -4<=lval Hd q Iv -> -7-4*p4 q<=Iv.
Proof.
Local Transparent lval.
unfold lval,bres. intros HH L.
 pose proof (lin3e93_sweep.four_pos q) as P. rewrite lin3e93_sweep.fourS in L.
 destruct Hd as [|a [|c t]];cbn [hok hv] in *;[lia| |discriminate].
 apply Nat.leb_le in HH. assert (Z.of_nat a*(4*p4 q)<=4*p4 q) by nia. lia.
Qed.
End lin3f79_pot.

Module lin3f79_base.
(* A step of a register over an object. The object is a word, so the cells of a run are counted by conserve_K. The step
   bounds the change in potential as well. *)
Import lin3r_rules lin3e93_sweep lin3e107_cfold lin3f79_pot.
(* An event turns the object obj into beh; a step leaves nothing behind it. *)
Definition First (s : sst) (obj : side -> side) (A : nat) (beh : side -> side) (B : nat) (a : sst) : Prop :=
  isWord obj A /\ forall W G, Rep s W G ->
  (16 * ivS a + Z.of_nat A <= 16 * ivS s + Z.of_nat B + Phi a - Phi s)%Z /\
  forall n, exists W' G' n', Rep a W' G' /\
    forall l r, cfgS s W l n ([S0]^^(N.to_nat G) *> obj r) -[tm]->* cfgS a W' l n' ([S0]^^(N.to_nat G') *> beh r).
Definition StepOKL s obj len s' := First s obj len (fun r => r) 0 s'.
Theorem first_join s obj A beh B a t : First s obj A beh B a -> StepOKL a beh B t -> StepOKL s obj A t.
Proof.
  intros [O R] [_ S]. split; [exact O|]. intros W G HR. destruct (R W G HR) as [L Run]. split.
  - destruct (Run 0) as (W1 & G1 & _ & HR1 & _). destruct (S W1 G1 HR1) as [M _]. lia.
  - intro n. destruct (Run n) as (W1 & G1 & n1 & HR1 & R1). destruct (S W1 G1 HR1) as [_ Next]. destruct (Next n1) as (W2 & G2 & n2 & HR2 & R2).
    exists W2, G2, n2. split; [exact HR2|]. intros l r. exact (evstep_trans _ _ _ _ (R1 l r) (R2 l r)).
Qed.
Lemma StepOKL_trans s o1 a1 s1 o2 a2 s2 : StepOKL s o1 a1 s1 -> StepOKL s1 o2 a2 s2 -> StepOKL s (fun r => o1 (o2 r)) (a1 + a2) s2.
Proof.
  intros [O R] S. refine (first_join _ _ _ o2 a2 s1 _ _ S). split; [exact (word_app _ _ _ _ O (proj1 S))|].
  intros W G HR. destruct (R W G HR) as [L Run]. split; [lia|]. intro n. destruct (Run n) as (W1 & G1 & n1 & HR1 & R1).
  exists W1, G1, n1. exact (conj HR1 (fun l r => R1 l (o2 r))).
Qed.
Lemma StepOKL_id s : StepOKL s (fun r => r) 0 s.
Proof. split; [exact word_id|]. intros W G HR. split; [lia|]. intro n. exists W, G, n. split; [exact HR|]. intros. apply evstep_refl. Qed.
Lemma StepOKL_law s obj len s' W G : StepOKL s obj len s' -> Rep s W G -> Law s len s'.
Proof. intros [_ A] HR. destruct (A W G HR) as [L _]. unfold Law. lia. Qed.
Lemma step_same s o o' len d : (forall r, o' r = o r) -> StepOKL s o len d -> StepOKL s o' len d.
Proof.
  intros E [(w & F & L) A]. split; [exists w; split; [intro r; rewrite E; apply F|exact L]|]. intros W G HR. destruct (A W G HR) as [M Run].
  split; [exact M|]. intro n. destruct (Run n) as (W1 & G1 & n1 & HR1 & R1). exists W1, G1, n1. split; [exact HR1|]. intros l r. rewrite E. apply R1.
Qed.
(* the run of a step with its cells *)
Theorem step_run s obj len s' W G : StepOKL s obj len s' -> Rep s W G -> forall l n r, exists W' G' n', Rep s' W' G' /\
  cfgS s W l n ([S0]^^(N.to_nat G) *> obj r) -[tm]->* cfgS s' W' l n' ([S0]^^(N.to_nat G') *> r) /\
  n' + clS s' W' + N.to_nat G' = n + clS s W + N.to_nat G + len.
Proof.
  intros [(w & E & <-) A] HR l n r. destruct (A W G HR) as [_ Run]. destruct (Run n) as (W1 & G1 & n1 & HR1 & R1).
  exists W1, G1, n1. split; [exact HR1|]. split; [apply R1|]. destruct s as [[[k Hd] q] I], s' as [[[k1 Hd1] q1] I1].
  assert (C := conserve_K k Hd W n ([S0]^^(N.to_nat G) ++ w) k1 Hd1 W1 n1 ([S0]^^(N.to_nat G1))
    ltac:(intros l0 r0; rewrite Str_app_assoc, <- E; apply R1)). rewrite length_app, !lin3e107_cons.len_p1 in C. cbn [clS]. lia.
Qed.
(* The register s reads the tape X down to its rest Y and then satisfies P. *)
Definition reads_to (s : sst) (X Y : side) (P : sst -> Prop) : Prop := exists o l e, StepOKL s o l e /\ X = o Y /\ P e.
Lemma reads_then s o l e Y Z P : StepOKL s o l e -> reads_to e Y Z P -> reads_to s (o Y) Z P.
Proof. intros A (o2 & l2 & e2 & B & -> & H). exists (fun r => o (o2 r)), (l + l2), e2. exact (conj (StepOKL_trans _ _ _ _ _ _ _ A B) (conj eq_refl H)). Qed.
End lin3f79_base.

Module lin3f79_train.
(* A train by its run. Read s w g d : from s the word w with g blanks behind it leads to d;  Train s gs d : the markers with the gaps gs do;  Obj : a train and its end.
   They compose by StepOKL_trans; the register d is a value of the statement, no function computes it. *)
Import lin3d25_train lin3d28_dd lin3e17_val lin3e51_sweepv lin3e82_word lin3e93_sweep lin3e107_cfold lin3e111_marg lin3e126_read lin3f79_pot
 lin3f79_base.
Local Opaque p4 passesZ.
(* the price: the count of cells against the value *)
Lemma room_low e k Hd q Iv g : (0 <= low e)%Z -> (0 <= fee e)%Z -> hok Hd = true -> Room e (k, Hd, q, Iv) g -> (-7 - 4 * p4 q <= Iv)%Z.
Proof.
  intros L F HH [_ R]. unfold roomy in R. destruct (turn e); [|apply (low_iv Hd q Iv HH); lia].
  destruct R as (Q2 & hi & S & P). pose proof (four_pos q). pose proof (four_pos (more e)). assert (0 <= hi)%Z by nia.
  destruct Hd as [|hd [|? ?]]; cbn [Span] in S; [lia|nia|contradiction].
Qed.
Lemma next_cost e k Hd q Iv g len : hok Hd = true -> 1 <= q -> more e <= 3 -> (-256 <= plus e <= 152)%Z ->
  rk k + (if turn e then 2 else 1) <= 2 * more e + rk (kind e) -> (-7 - 4 * p4 q <= Iv <= 4 * p4 q)%Z -> (Z.of_nat len <= 16 * g + 1000)%Z -> Law (k, Hd, q, Iv) len (next e (k, Hd, q, Iv) g).
Proof.
  intros HH Q M3 PL T B C.
  assert (P : (1 <= p4 (more e) <= 64)%Z) by (clear - M3; destruct (more e) as [|[|[|[|u]]]]; rewrite ?p4_0, ?p4_1, ?p4_2, ?p4_3; lia).
  pose proof (four_pos q) as PP. assert (P4 : (4 <= p4 q)%Z) by (pose proof (p4_pred q Q); pose proof (four_pos (q - 1)); lia).
  unfold Law. apply law_key.
  - unfold next, rk in *. destruct Hd as [|hd [|? ?]]; [| |discriminate HH]; destruct (turn e); cbn [rho length]; lia.
  - cbn [szS]. unfold next, zl. destruct (turn e); [|cbn [ivS]; nia].
    destruct Hd as [|hd [|? ?]]; [| |discriminate HH]; cbn [ivS].
    + assert (p4 (more e) * (2 * p4 q - Iv) <= 64 * (6 * p4 q + 7))%Z by nia. lia.
    + assert (p4 (more e) * (4 * p4 q - Iv) <= 64 * (8 * p4 q + 7))%Z by nia. lia.
Qed.
Lemma next_law k Hd q Iv w e g W G : reads k w (bres Iv) (Z.of_nat q) = Some e -> Room e (k, Hd, q, Iv) (Z.of_N g) -> Rep (k, Hd, q, Iv) W G ->
  Law (k, Hd, q, Iv) (length (cells w) + N.to_nat g) (next e (k, Hd, q, Iv) (Z.of_N g)).
Proof.
  intros H R HR. destruct (rep_up _ _ _ _ _ _ HR) as [HH UP]. destruct (bres_spec Iv) as (_ & _ & Hb).
  assert (Q : 1 <= q) by (destruct HR as (NE & L & _); destruct W; [congruence|cbn [length] in L; lia]).
  destruct (row_fact _ _ _ _ _ Hb (Zle_0_nat q) H) as ((L0 & F0 & PL) & M3 & T).
  pose proof (room_low e k Hd q Iv _ L0 F0 HH R) as LO.
  assert (C : length (cells w) <= 15) by (destruct w; cbv; lia).
  apply next_cost; [exact HH|exact Q|exact M3|exact PL|destruct (turn e); apply T|lia|lia].
Qed.
Definition Read (s : sst) (w : word) (g : N) (d : sst) : Prop :=
  StepOKL s (fun r => cells w *> [S0]^^(N.to_nat g) *> r) (length (cells w) + N.to_nat g) d.
Definition Train (s : sst) (gs : list N) (d : sst) : Prop := StepOKL s (trainR (map N.to_nat gs)) (tlenN gs) d.
Definition Obj (s : sst) (o : sobj) (d : sst) : Prop := StepOKL s (fun r => objsV [o] r) (olen1 o) d.
Theorem read_ok k Hd q Iv w g e : reads k w (bres Iv) (Z.of_nat q) = Some e -> Room e (k, Hd, q, Iv) (Z.of_N g) ->
  Read (k, Hd, q, Iv) w g (next e (k, Hd, q, Iv) (Z.of_N g)).
Proof.
  intros H R. split.
  - exists (cells w ++ [S0]^^(N.to_nat g)). split; [intro r; symmetry; apply Str_app_assoc|rewrite length_app, lin3e107_cons.len_p1; reflexivity].
  - intros W G HR. split; [pose proof (next_law _ _ _ _ _ _ _ W G H R HR) as L; unfold Law in L; lia|].
    exact (land_step _ _ _ _ _ _ _ _ _ (read_run k Hd q Iv w g e H R) W G HR).
 Qed.
(* the same with every number given: a reading that keeps the head digits, and the two turns *)
Lemma read_keep k Hd q Iv w g e k' q' Iv' : reads k w (bres Iv) (Z.of_nat q) = Some e -> turn e = false -> kind e = k' ->
  (fee e <= Z.of_N g)%Z -> (low e <= lval Hd q Iv)%Z -> (k = K1 -> plus e = 28 -> lval Hd q Iv + 8 <= p4 (S q))%Z ->
  more e + q = q' -> (p4 (more e) * Iv + plus e - Z.of_N g = Iv')%Z -> Read (k, Hd, q, Iv) w g (k', Hd, q', Iv').
Proof.
  intros H T <- F L U <- <-. pose proof (read_ok k Hd q Iv w g e H) as R. unfold Room, roomy, next in R. rewrite T in R.
  exact (R (conj F (conj L U))).
Qed.
Lemma train_nil s : Train s [] s.
Proof. exact (StepOKL_id s). Qed.
Lemma train_cons s g a gs d : Read s Mark g a -> Train a gs d -> Train s (g :: gs) d.
Proof. exact (StepOKL_trans s _ _ a _ _ d). Qed.
Lemma train_one s g d : Read s Mark g d -> Train s [g] d.
Proof. intro H. exact (train_cons _ _ _ _ _ H (train_nil d)). Qed.
Lemma train_app gs : forall s a hs d, Train s gs a -> Train a hs d -> Train s (gs ++ hs) d.
Proof.
  intros s a hs d A B. unfold Train.
  assert (E : tlenN (gs ++ hs) = tlenN gs + tlenN hs) by (clear; induction gs as [|g gs IH]; [reflexivity|cbn [app tlenN]; rewrite IH; lia]).
  assert (T : forall r, trainR (map N.to_nat (gs ++ hs)) r = trainR (map N.to_nat gs) (trainR (map N.to_nat hs) r)) by (clear; induction gs as [|g gs IH]; intro r; [reflexivity|cbn [app map trainR]; rewrite IH; reflexivity]).
  rewrite E. exact (step_same _ _ _ _ _ T (StepOKL_trans _ _ _ _ _ _ _ A B)).
Qed.
Lemma obj_long s gs a g d : Train s gs a -> Read a Long g d -> Obj s (OA gs g) d.
Proof. exact (StepOKL_trans s _ _ a _ _ d). Qed.
(* what a frozen word leaves: a train and a short end *)
Lemma behind_ok p g u v a : Train u (dtsN p) v -> Read v Short g a ->
  StepOKL u (train Short p (N.to_nat g)) (tlenN (dtsN p) + (14 + N.to_nat g)) a.
Proof. intros H K. unfold train. rewrite <-dts_dtsN. exact (StepOKL_trans _ _ _ _ _ _ _ H K). Qed.
End lin3f79_train.
