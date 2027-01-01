(* One step of a register over an object, the number of cells it passes against the loss of value, and how steps are put together. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require raw_table.
From L3 Require Import frozen_word.
Import ListNotations.
Import register_head register_state machine_rules register_cells contact_child_words frozen_word margin_range reading_table raw_register raw_table.
Local Open Scope Z_scope.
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
Lemma rep_up k Hd q Iv x G : Rep (k,Hd,q,Iv) x G -> hok Hd=true /\ Iv<=4*p4 q.
Proof.
 intros (HH & Q & _ & (_ & L & I) & HV). split;[exact HH|].
 destruct (digit_sum.sums _ I) as (_ & S & E). rewrite L in E.
 rewrite (pow_dig q (length Hd)) in E by (destruct (hok_cases Hd HH) as [->|[->| ->]];cbn;lia).
 unfold val,digit_sum.fs,whole in HV. rewrite fourS in HV. lia.
Qed.
Lemma rep_floor k Hd q Iv x G : Rep (k,Hd,q,Iv) x G -> 0<=Iv+Z.of_N G+Z.of_nat (length Hd)*p4 (S q).
Proof.
 intros (_ & _ & _ & (_ & _ & I) & HV). destruct (digit_sum.sums _ I) as (S & _).
 unfold val,digit_sum.fs,whole in HV. lia.
Qed.
Local Open Scope nat_scope.
(* A step of a register over an object. The object is a word, so the cells of a run are counted by conserve_K. The step
   bounds the change in potential as well. *)
(* An event turns the object obj into beh; a step leaves nothing behind it. *)
Definition First (s : sst) (obj : side -> side) (A : nat) (beh : side -> side) (B : nat) (a : sst) : Prop :=
  isWord obj A /\ forall W G, Rep s W G ->
  (16 * ivS a + Z.of_nat A <= 16 * ivS s + Z.of_nat B + Phi a - Phi s)%Z /\
  exists W' G' j, Rep a W' G' /\
    forall l n r, cfgS s W l n ([S0]^^(N.to_nat G) *> obj r) -[tm]->* cfgS a W' l (j + n) ([S0]^^(N.to_nat G') *> beh r).
Definition StepOKL s obj len s' := First s obj len (fun r => r) 0 s'.
Theorem first_join s obj A beh B a t : First s obj A beh B a -> StepOKL a beh B t -> StepOKL s obj A t.
Proof.
  intros [O R] [_ S]. split; [exact O|]. intros W G HR. destruct (R W G HR) as (L & W1 & G1 & j & HR1 & R1). destruct (S W1 G1 HR1) as (M & W2 & G2 & i & HR2 & R2).
  split; [lia|]. exists W2, G2, (i + j). split; [exact HR2|]. intros l n r. rewrite <- Nat.add_assoc. exact (evstep_trans _ _ _ _ (R1 l n r) (R2 l (j + n) r)).
Qed.
Lemma StepOKL_trans s o1 a1 s1 o2 a2 s2 : StepOKL s o1 a1 s1 -> StepOKL s1 o2 a2 s2 -> StepOKL s (fun r => o1 (o2 r)) (a1 + a2) s2.
Proof.
  intros [O R] S. refine (first_join _ _ _ o2 a2 s1 _ _ S). split; [exact (word_app _ _ _ _ O (proj1 S))|].
  intros W G HR. destruct (R W G HR) as (L & W1 & G1 & j & HR1 & R1). split; [lia|]. exists W1, G1, j. exact (conj HR1 (fun l n r => R1 l n (o2 r))).
Qed.
Lemma StepOKL_id s : StepOKL s (fun r => r) 0 s.
Proof. split; [exact word_id|]. intros W G HR. split; [lia|]. exists W, G, 0. split; [exact HR|]. intros. apply evstep_refl. Qed.
Lemma StepOKL_law s obj len s' W G : StepOKL s obj len s' -> Rep s W G -> Law s len s'.
Proof. intros [_ A] HR. destruct (A W G HR) as [L _]. unfold Law. lia. Qed.
(* The run of an event with its cells: a run makes no cells, so the cells of the object and of what it becomes are counted too. *)
Theorem first_run s obj A beh B a W G : First s obj A beh B a -> isWord beh B -> Rep s W G -> forall l n r, exists W' G' n', Rep a W' G' /\
  cfgS s W l n ([S0]^^(N.to_nat G) *> obj r) -[tm]->* cfgS a W' l n' ([S0]^^(N.to_nat G') *> beh r) /\
  n' + clS a W' + N.to_nat G' + B = n + clS s W + N.to_nat G + A.
Proof.
  intros [O R] Bw HR l n r. destruct (R W G HR) as (_ & W1 & G1 & j & HR1 & R1).
  exists W1, G1, (j + n). split; [exact HR1|]. split; [apply R1|]. exact (run_cells _ _ _ _ _ _ _ _ _ _ _ _ O Bw (fun l0 r0 => R1 l0 n r0)).
Qed.
Corollary step_run s obj len s' W G : StepOKL s obj len s' -> Rep s W G -> forall l n r, exists W' G' n', Rep s' W' G' /\
  cfgS s W l n ([S0]^^(N.to_nat G) *> obj r) -[tm]->* cfgS s' W' l n' ([S0]^^(N.to_nat G') *> r) /\
  n' + clS s' W' + N.to_nat G' = n + clS s W + N.to_nat G + len.
Proof.
  intros H R l n r. destruct (first_run _ _ _ _ _ _ _ _ H word_id R l n r) as (W' & G' & n' & R' & Run & C). exists W', G', n'. rewrite Nat.add_0_r in C. exact (conj R' (conj Run C)).
Qed.
(* The register s reads the tape X down to its rest Y and then satisfies P. *)
Definition reads_to (s : sst) (X Y : side) (P : sst -> Prop) : Prop := exists o l e, StepOKL s o l e /\ X = o Y /\ P e.
Lemma reads_then s o l e Y Z P : StepOKL s o l e -> reads_to e Y Z P -> reads_to s (o Y) Z P.
Proof. intros A (o2 & l2 & e2 & B & -> & H). exists (fun r => o (o2 r)), (l + l2), e2. exact (conj (StepOKL_trans _ _ _ _ _ _ _ A B) (conj eq_refl H)). Qed.
(* A train by its run. Read s w g d : from s the word w with g blanks behind it leads to d;  Train s gs d : the markers with the gaps gs do.
   They compose by StepOKL_trans; the register d is a value of the statement, no function computes it. *)
(* the price: the count of cells against the value *)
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
Lemma next_law k Hd q Iv w e g W G : reads k w (bres Iv) = Some e -> Room e w (k, Hd, q, Iv) (Z.of_N g) -> Rep (k, Hd, q, Iv) W G ->
  Law (k, Hd, q, Iv) (length (cells w) + N.to_nat g) (next e (k, Hd, q, Iv) (Z.of_N g)).
Proof.
  intros H (_ & Lo & _) HR. destruct (rep_up _ _ _ _ _ _ HR) as [HH UP]. destruct (bres_spec Iv) as (_ & _ & Hb).
  destruct (row_fact _ _ _ _ Hb H) as (PL & M3 & T). pose proof (asks k w (bres Iv) Hb). pose proof (four_pos q). rewrite fourS in Lo.
  assert (C : length (cells w) <= 15) by (destruct w; cbv; lia).
  apply next_cost; [exact HH|exact (proj1 (proj2 HR))|exact M3|exact PL|destruct (turn e); apply T| |lia].
  destruct (hok_cases Hd HH) as [->|[->| ->]]; cbn [length] in Lo; lia.
Qed.
Definition Read (s : sst) (w : word) (g : N) (d : sst) : Prop :=
  StepOKL s (fun r => cells w *> [S0]^^(N.to_nat g) *> r) (length (cells w) + N.to_nat g) d.
Definition Train (s : sst) (gs : list N) (d : sst) : Prop := StepOKL s (trainR (map N.to_nat gs)) (tlenN gs) d.
Theorem read_ok k Hd q Iv w g e : reads k w (bres Iv) = Some e -> Room e w (k, Hd, q, Iv) (Z.of_N g) ->
  Read (k, Hd, q, Iv) w g (next e (k, Hd, q, Iv) (Z.of_N g)).
Proof.
  intros H R. split.
  - exists (cells w ++ [S0]^^(N.to_nat g)). split; [intro r; symmetry; apply Str_app_assoc|rewrite length_app, tape_width.len_p1; reflexivity].
  - intros W G HR. split; [pose proof (next_law _ _ _ _ _ _ _ W G H R HR) as L; unfold Law in L; lia|].
    pose proof HR as (HH & Q & _). destruct R as (Fe & Lo & Q2 & U). rewrite <- N_nat_Z in Fe.
    destruct (read_raw k Hd q Iv w (N.to_nat g) e H HH Q Q2 Fe Lo U W G HR) as (W' & G' & j & R' & _ & Run).
    rewrite N_nat_Z in R', Run. exists W', G', j. exact (conj R' Run).
Qed.
(* the same with every number given, for a reading that keeps the head digits *)
Lemma read_keep k Hd q Iv w g e k' q' Iv' : reads k w (bres Iv) = Some e -> turn e = false -> Room e w (k, Hd, q, Iv) (Z.of_N g) -> kind e = k' ->
  more e + q = q' -> (p4 (more e) * Iv + plus e - Z.of_N g = Iv')%Z -> Read (k, Hd, q, Iv) w g (k', Hd, q', Iv').
Proof. intros H T Ro <- <- <-. pose proof (read_ok k Hd q Iv w g e H Ro) as R. unfold next in R. rewrite T in R. exact R. Qed.
Lemma train_nil s : Train s [] s.
Proof. exact (StepOKL_id s). Qed.
Lemma train_cons s g a gs d : Read s Mark g a -> Train a gs d -> Train s (g :: gs) d.
Proof. exact (StepOKL_trans s _ _ a _ _ d). Qed.
Lemma train_one s g d : Read s Mark g d -> Train s [g] d.
Proof. intro H. exact (train_cons _ _ _ _ _ H (train_nil d)). Qed.
(* THE EXACT TRAIN. A register reads the train that one of size n has left, and every marker takes its value I to 4 I + 4 - g. Only the value behind the
   train is asked for: it is the least of all, but for the last few that the digits of a K1 register need. *)
Theorem exact_train k Hd n : k <> KV -> hok Hd = true -> forall q I, (2 | I)%Z \/ k = KE /\ bres I <= 2 -> let J := absI I (dtsN n) in
  (0 <= lval Hd (q + n) J)%Z -> (k = K1 -> 278 <= lval Hd (q + n) J)%Z -> Train (k, Hd, q, I) (dtsN n) (k, Hd, q + n, J).
Proof.
  intros K HH. induction n as [|n IH]; intros q I B J L0 L1; [unfold J; rewrite Nat.add_0_r; apply train_nil|].
  pose proof (absI_train (S n) I) as E. cbv zeta in E. fold J in E. pose proof (six_LZ n) as Six.
  unfold J in *. cbn [dtsN absI] in *. set (I' := (4 * I + 4 - Z.of_N (6 * register_jump.LpN n))%Z) in *. replace (q + S n) with (S q + n) in * by lia.
  assert (V : (0 <= lval Hd q I - Z.of_nat (bres I) /\ (k = K1 -> 24 <= lval Hd q I - Z.of_nat (bres I)))%Z).
  { unfold lval in *. replace (S (S q + n)) with (S n + S q) in * by lia. rewrite p4plus in *.
    destruct (bres_spec (absI I' (dtsN n))) as (_ & _ & B4). set (J' := absI I' (dtsN n)) in *. set (h := (hv Hd * p4 (S q))%Z) in *.
    replace (hv Hd * (p4 (S n) * p4 (S q)))%Z with (p4 (S n) * h)%Z in * by (unfold h; ring).
    assert (F : (15 * (J' + p4 (S n) * h) = p4 (S n) * (15 * (I + h) + 30 - 8 * p4 (S n)) - 22)%Z) by (rewrite Z.mul_add_distr_l, E; ring).
    clearbody h J'. clear - F L0 L1 B4. rewrite fourS in *.
    destruct n as [|[|n]]; [change (p4 0)%Z with 1%Z in *; split; [lia|intro E; specialize (L1 E); lia]|change (p4 1)%Z with 4%Z in *; split; [lia|intro E; specialize (L1 E); lia]|].
    pose proof (compare_p4 2 (S (S n)) ltac:(lia) : 16 <= _)%Z as P. set (x := (p4 (S (S n)))%Z) in *. clearbody x. clear L1.
    assert (24 <= I + h)%Z by (apply Z.nlt_ge; intro N; pose proof (Z.mul_le_mono_nonneg_l (15 * (I + h) + 30 - 8 * (4 * x)) (-1) (4 * x) ltac:(lia) ltac:(lia)); lia). split; [lia|intros _; lia]. }
  destruct V as [V0 V1]. refine (train_cons _ _ _ _ _ _ (IH (S q) I' _ L0 L1)); [|left; exists (2 * I + 3 - 4 * p4 n)%Z; unfold I'; lia].
  assert (R : reads k Mark (bres I) = Some (Row k false 1 4) /\ (least k Mark (bres I) <= lval Hd q I)%Z /\ bres I < 4).
  { assert (C : bres I = 0 \/ bres I = 2 \/ k = KE /\ bres I = 1) by (destruct B as [[v ->]|[-> B]]; [assert (bres (v * 2) = 0 \/ bres (v * 2) = 2) by (unfold bres; lia); tauto|destruct (bres I) as [|[|[|b]]]; [auto..|lia]]).
    destruct k; [| |contradiction]; destruct C as [C|[C|[D C]]]; try discriminate D; rewrite C in *; (split; [reflexivity|]); cbn [least]; split; lia. }
  destruct R as (R & Lo & B4). pose proof (four_pos n) as Pn. pose proof (asks k Mark _ B4) as (Fe & _). pose proof (four_pos (S q)) as Pq.
  apply (read_keep _ _ _ _ _ _ _ _ _ _ R); cbn [kind more plus]; [reflexivity| |reflexivity|reflexivity|rewrite p4_1; reflexivity].
  unfold Room. cbn [turn plus]. split; [lia|]. split; [|split; discriminate]. unfold lval in Lo. destruct (hok_cases Hd HH) as [->|[->| ->]]; cbn [hv length] in *; lia.
Qed.
(* A step that leaves nothing behind, without its cells and its law. *)
Lemma step_raw s obj len s' : StepOKL s obj len s' -> StepD false s obj (fun r => r) 0 s'.
Proof. intros [_ A] x G R. destruct (A x G R) as (_ & y & H & j & S & Run). exists y, H, j. split; [exact S|]. split; [lia|exact Run]. Qed.
(* a train and its end *)
Lemma train_ok w p g s v a : Train s (dtsN p) v -> Read v w g a ->
  StepOKL s (train w p (N.to_nat g)) (tlenN (dtsN p) + (length (cells w) + N.to_nat g)) a.
Proof. intros H K. unfold train. rewrite <-register_state.dts_dtsN. exact (StepOKL_trans _ _ _ _ _ _ _ H K). Qed.
