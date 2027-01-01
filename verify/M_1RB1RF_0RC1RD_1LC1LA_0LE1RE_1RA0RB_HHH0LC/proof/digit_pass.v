(* One pass of the head over a word whose digits may be too large, as an operation on the list of digits. *)
From L3 Require sweep_round.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Lia List Arith ZArith Bool.
From L3 Require machine_rules sweep_tape register_round.
Import machine_rules sweep_tape sweep_round register_round.
Import ListNotations.
Local Open Scope nat_scope.
Inductive dres := DTurn (D' : list nat) | DEnd (K : list nat) | DFail.
(* The stack goes back with rev_append: the evaluated start runs this pass, and rev takes a walk over the list for each digit. *)
Fixpoint dsc (K D : list nat) : dres :=
  match D with
  | [] => DEnd K
  | d :: D' =>
    if d <=? 1 then dsc (d :: K) D' else
    match K with
    | p :: K' =>
      if 1 <=? p then DTurn (rev_append K' ((p - 1) :: (d - 2) :: D'))
      else match K' with
           | pp :: K'' => if d <=? 3 then dsc ((d - 2) :: 1 :: S pp :: K'') D'
                          else DTurn (rev_append K'' (S pp :: 0 :: (d - 4) :: D'))
           | [] => DFail
           end
    | [] => DFail
    end
  end.
(* The whole pass over D from the stack K: the digits it leaves, and the blanks it reads at the end. *)
Definition dfull (K D : list nat) : option (list nat * nat) :=
  match dsc K D with
  | DTurn D' => Some (D', 0)
  | DEnd (S f :: K) => Some (rev (f :: K), 2)
  | DEnd (0 :: b :: K) => Some (rev (0 :: S b :: K), 4)
  | _ => None
  end.
Lemma dsc_push A : Forall (fun x => x <= 1) A -> forall K D, dsc K (A ++ D) = dsc (rev A ++ K) D.
Proof.
  induction 1 as [|a A Ha HA IH]; intros K D; [reflexivity|]. cbn [app dsc]. apply Nat.leb_le in Ha. rewrite Ha, IH.
  cbn [rev]. rewrite <- app_assoc. reflexivity.
Qed.
Lemma dsc_app A : forall K B,
  dsc K (A ++ B) = match dsc K A with DEnd K2 => dsc K2 B | DTurn D' => DTurn (D' ++ B) | DFail => DFail end.
Proof.
  induction A as [|a A IH]; intros K B; [reflexivity|]. cbn [app dsc]. destruct (a <=? 1); [apply IH|].
  destruct K as [|p K']; [reflexivity|]. destruct (1 <=? p).
  - rewrite !rev_append_rev, <- app_assoc. reflexivity.
  - destruct K' as [|pp K'']; [reflexivity|]. destruct (a <=? 3); [apply IH|]. rewrite !rev_append_rev, <- app_assoc. reflexivity.
Qed.
(* A pass never looks at what lies under its own digits. *)
Lemma dsc_under K0 D : forall K, match dsc K D with
  | DEnd K' => dsc (K ++ K0) D = DEnd (K' ++ K0) | DTurn D' => dsc (K ++ K0) D = DTurn (rev K0 ++ D') | DFail => True end.
Proof.
  induction D as [|d D IH]; intro K; [reflexivity|]. cbn [dsc]. destruct (d <=? 1); [exact (IH (d :: K))|].
  destruct K as [|p K]; [exact I|]. cbn [app]. destruct (1 <=? p); [rewrite !rev_append_rev, rev_app_distr, <- app_assoc; reflexivity|].
  destruct K as [|pp K]; [exact I|]. cbn [app]. destruct (d <=? 3); [exact (IH ((d - 2) :: 1 :: S pp :: K))|rewrite !rev_append_rev, rev_app_distr, <- app_assoc; reflexivity].
Qed.
Notation dround := (dfull []).
Lemma dfull_under K0 D D' c : dfull [] D = Some (D', c) -> dfull K0 D = Some (rev K0 ++ D', c).
Proof.
  unfold dfull. pose proof (dsc_under K0 D []) as U. cbn [app] in U. intro E.
  destruct (dsc [] D) as [D1|[|[|f] [|b K]]|]; try discriminate; rewrite U; injection E as <- <-; cbn [app rev]; rewrite ?rev_app_distr, <- ?app_assoc; reflexivity.
Qed.
Lemma dsc_ne D : forall K K', K <> [] -> dsc K D = DEnd K' -> K' <> [].
Proof.
  induction D as [|d D IH]; intros K K' N E; cbn [dsc] in E; [injection E; intros <-; exact N|].
  destruct (d <=? 1); [refine (IH _ _ _ E); discriminate|]. destruct K as [|p [|pp K]]; [discriminate|destruct (1 <=? p); discriminate|].
  destruct (1 <=? p); [discriminate|]. destruct (d <=? 3); [refine (IH _ _ _ E); discriminate|discriminate].
Qed.
Lemma rndc_len cin w : length (fst (fst (rndc cin w))) = length w.
Proof.
  induction w as [|x w IH]; [reflexivity|].
  destruct x; cbn [rndc]; try reflexivity;
    destruct (rndc cin w) as [[w' c] e]; cbn [fst length] in *; rewrite IH; reflexivity.
Qed.
(* THE TAPE. The stack K stands on the tape with two cells more for each digit. On the way back every digit takes one from its right neighbour, so only the first one grows. *)
Definition sk (K : list nat) : list nat := map (fun x => 2 + x) K.
Lemma sk_stk K : sk K = stk (rev K).
Proof. unfold sk, stk. rewrite map_rev, rev_involutive. apply map_ext. intro a. lia. Qed.
Lemma dt_S m X : dt (S m) ++ X = repeat Tp m ++ T1 :: X.
Proof. cbn [dt]. rewrite <- app_assoc. reflexivity. Qed.
Lemma dt_step d X r : rs (Tp :: dt (S d) ++ X) r = [S0;S0] *> rs (dt d ++ X) r.
Proof. destruct d as [|[|d]]; reflexivity. Qed.
Lemma st_turn_dt l L p d X r : CBr l ((3 + p) :: L) (Tp :: dt (S d) ++ X) r -[tm]->* CHr l L (repeat Tp p ++ T1 :: dt d ++ X) r.
Proof.
  pose proof (st_turn_end l L p (rs (dt d ++ X) r)) as Go. unfold CBr, CHr in *. rewrite dt_step. rewrite rs_repP in *. exact Go.
Qed.
Lemma st_merge_dt l L s d X r : CBr l (2 :: s :: L) (Tp :: dt (S d) ++ X) r -[tm]->* CBr l (3 :: S s :: L) (dt d ++ X) r.
Proof. unfold CBr. rewrite dt_step. exact (st_merge_end l L s (rs (dt d ++ X) r)). Qed.
Lemma walk_back K : forall p D l r, CHr l (sk K) (repeat Tp p ++ T1 :: enc D) r -[tm]->* CHr l [] (enc (inc_head (rev K ++ p :: D))) r.
Proof.
  induction K as [|k K IH]; intros p D l r; rewrite <- dt_S; [apply evstep_refl|]. eapply evstep_trans; [apply st_holer|].
  eapply evstep_trans; [exact (st_turn_dt l (sk K) k p (enc D) r)|]. cbn [rev]. rewrite <- app_assoc. exact (IH k (p :: D) l r).
Qed.
Lemma walk_back_end K l r : K <> [] -> CHr l (sk K) [Tp] r -[tm]->* CHr l [] (enc (inc_head (rev K))) r.
Proof.
  destruct K as [|k K]; [congruence|]. intros _. eapply evstep_trans; [apply st_holer|]. exact (evstep_trans _ _ _ _ (st_turn_end l (sk K) k r) (walk_back K k [] l r)).
Qed.
(* ONE PASS on the tape, from any stack. *)
Theorem pass_run D : forall K l r, match dsc K D with
  | DEnd K' => CBr l (sk K) (enc D) r -[tm]->* CBr l (sk K') [] r
  | DTurn D' => CBr l (sk K) (enc D) r -[tm]->* CHr l [] (enc (inc_head D')) r
  | DFail => True end.
Proof.
  induction D as [|d D IH]; intros K l r; [apply evstep_refl|].
  assert (Go : forall K1 R, CBr l (sk K) (enc (d :: D)) r -[tm]->* CBr l (sk K1) (enc D) r -> R = dsc K1 D -> match R with
    | DEnd K' => CBr l (sk K) (enc (d :: D)) r -[tm]->* CBr l (sk K') [] r
    | DTurn D' => CBr l (sk K) (enc (d :: D)) r -[tm]->* CHr l [] (enc (inc_head D')) r | DFail => True end).
  { intros K1 R H ->. specialize (IH K1 l r). destruct (dsc K1 D); try exact I; exact (evstep_trans _ _ _ _ H IH). }
  destruct d as [|[|d]]; [exact (Go (0 :: K) _ (st_T0r _ _ _ _) eq_refl)|exact (Go (1 :: K) _ (st_T1r _ _ _ _) eq_refl)|]. cbn [dsc Nat.leb].
  destruct K as [|[|p] K]; [exact I| |cbn [Nat.leb Nat.sub]; rewrite !Nat.sub_0_r, rev_append_rev; exact (evstep_trans _ _ _ _ (st_turn_dt l (sk K) p d _ r) (walk_back K p (d :: D) l r))].
  destruct K as [|pp K]; [exact I|]. pose proof (st_merge_dt l (sk K) (2 + pp) d (enc D) r) as M.
  destruct d as [|[|e]]; [exact (Go (0 :: 1 :: S pp :: K) _ (evstep_trans _ _ _ _ M (st_T0r _ _ _ _)) eq_refl)|exact (Go (1 :: 1 :: S pp :: K) _ (evstep_trans _ _ _ _ M (st_T1r _ _ _ _)) eq_refl)|].
  cbn [Nat.leb Nat.sub]. rewrite Nat.sub_0_r, rev_append_rev. eapply evstep_trans; [exact M|]. eapply evstep_trans; [apply (st_turn_dt l _ 0 e)|].
  pose proof (walk_back (S pp :: K) 0 (e :: D) l r) as Q. cbn [rev] in Q. rewrite <- app_assoc in Q. exact Q.
Qed.
Lemma rev_once (K : list nat) : rev' K = rev K.
Proof. symmetry. apply rev_alt. Qed.
(* What a pass does when it ends with the stack K in front of the tail T: the digits that come back, the new tail, and the blanks it reads. *)
Definition at_tail (K : list nat) (T : tailT) : option (list nat * tailT * nat) :=
  match T, K with
  | t11, _ :: _ => Some (rev' K, t011, 4)
  | t011, _ :: _ => Some (rev' K, t0011, 4)
  | t0011, S f :: K1 => Some (rev' (f :: K1), t11, 0)
  | t0011, 0 :: b :: K1 => Some (rev' (1 :: S b :: K1), t011, 4)
  | _, S f :: K1 => Some (rev' (f :: K1), T, 2)
  | _, 0 :: b :: K1 => Some (rev' (0 :: S b :: K1), T, 4)
  | _, _ => None end.
Definition pass_by (K D : list nat) (T : tailT) : option (list nat * tailT * nat) :=
  match dsc K D with DTurn D' => Some (D', T, 0) | DEnd K' => at_tail K' T | DFail => None end.
Lemma at_tail_sound K T D T' c l r : at_tail K T = Some (D, T', c) -> CBr l (sk K) [] (tc T *> [S0]^^c *> r) -[tm]->* CHr l [] (enc (inc_head D)) (tc T' *> r).
Proof.
  assert (Turn : forall i f K1, (forall l L m r, CBr l ((3 + m) :: L) [] (i *> [S0;S0] *> r) -[tm]->* CHr l L (repeat Tp m ++ [T1]) (i *> r)) ->
    CBr l (sk (S f :: K1)) [] (i *> [S0;S0] *> r) -[tm]->* CHr l [] (enc (inc_head (rev (f :: K1)))) (i *> r)) by (intros i f K1 Go; exact (evstep_trans _ _ _ _ (Go l (sk K1) f r) (walk_back K1 f [] l _))).
  assert (Two : forall i b K1, (forall l L m r, CBr l ((3 + m) :: L) [] (i *> [S0;S0] *> r) -[tm]->* CHr l L (repeat Tp m ++ [T1]) (i *> r)) ->
    (forall l L s r, CBr l (2 :: s :: L) [] (i *> [S0;S0] *> r) -[tm]->* CBr l (3 :: S s :: L) [] (i *> r)) ->
    CBr l (sk (0 :: b :: K1)) [] (i *> [S0]^^4 *> r) -[tm]->* CHr l [] (enc (inc_head (rev (0 :: S b :: K1)))) (i *> r))
    by (intros i b K1 Go Me; exact (evstep_trans _ _ _ _ (Me l (sk K1) (2 + b) ([S0;S0] *> r)) (evstep_trans _ _ _ _ (Go l (sk (S b :: K1)) 0 r) (walk_back (S b :: K1) 0 [] l _)))).
  destruct T, K as [|[|f] K]; try discriminate; cbn [at_tail]; try (destruct K as [|b K]; [discriminate|]); intro H; injection H as <- <- <-; rewrite rev_once.
  - exact (Two [] b K st_turn_end st_merge_end).
  - exact (Turn [] f K st_turn_end).
  - exact (Two [S1] b K st_turn1 st_merge1).
  - exact (Turn [S1] f K st_turn1).
  - exact (evstep_trans _ _ _ _ (st_end11 _ _ _) (walk_back_end (0 :: K) _ _ ltac:(discriminate))).
  - exact (evstep_trans _ _ _ _ (st_end11 _ _ _) (walk_back_end (S f :: K) _ _ ltac:(discriminate))).
  - exact (evstep_trans _ _ _ _ (st_end011 _ _ _) (walk_back_end (0 :: K) _ _ ltac:(discriminate))).
  - exact (evstep_trans _ _ _ _ (st_end011 _ _ _) (walk_back_end (S f :: K) _ _ ltac:(discriminate))).
  - exact (evstep_trans _ _ _ _ (st_merge_end _ _ _ _) (evstep_trans _ _ _ _ (st_end11 _ _ _) (walk_back_end (1 :: S b :: K) _ _ ltac:(discriminate)))).
  - exact (evstep_trans _ _ _ _ (st_turn_end l (sk K) f _) (walk_back K f [] l _)).
Qed.
(* The pass with its way back: the first digit that comes back is one larger. *)
Definition sweep (K D : list nat) (T : tailT) : option (list nat * tailT * nat) :=
  match pass_by K D T with Some (D', T', c) => Some (inc_head D', T', c) | None => None end.
Theorem sweep_sound K D T D' T' c l r : sweep K D T = Some (D', T', c) ->
  CBr l (sk K) (enc D) (tc T *> [S0]^^c *> r) -[tm]->* CHr l [] (enc D') (tc T' *> r).
Proof.
  unfold sweep, pass_by. pose proof (pass_run D K l (tc T *> [S0]^^c *> r)) as P. destruct (dsc K D) as [D1|K1|]; [intro H; injection H as <- <- <-; exact P| |discriminate].
  destruct (at_tail K1 T) as [[[D1 T1] c1]|] eqn:E; [|discriminate]. intro H. injection H as <- <- <-. exact (evstep_trans _ _ _ _ P (at_tail_sound _ _ _ _ _ _ _ E)).
Qed.
(* One ROUND of a register: its first digit is 2, and the head enters with the stack [1]. *)
Definition roundT (D : list nat) (T : tailT) : option (list nat * tailT * nat) := match D with 2 :: D1 => sweep [1] D1 T | _ => None end.
Theorem roundT_sound D T D' T' c l n r : roundT D T = Some (D', T', c) ->
  cfgR l n (enc D) (tc T *> [S0]^^c *> r) -[tm]->+ cfgR l (3 + n) (enc D') (tc T' *> r).
Proof.
  destruct D as [|[|[|[|d]]] D]; try discriminate. intro H. exact (progress_evstep_trans _ _ _ _ (st_gadgetr l n (enc D) _) (sweep_sound [1] D T D' T' c (base l (3 + n)) r H)).
Qed.
Definition roundR (R R' : list nat * tailT) (c : nat) : Prop := roundT (fst R) (snd R) = Some (fst R', snd R', c).
(* The stack of a register whose first digit 2 has been read, and the pass that ends on it *)
Definition stkL (K : list nat) : list nat := sk (K ++ [1]).
Lemma stkL_stk K : stkL K = stk (1 :: rev K).
Proof. unfold stkL. rewrite sk_stk, rev_app_distr. reflexivity. Qed.
Lemma touch_walk D K l n R c : dsc [] D = DEnd K -> CBr (base l (3 + n)) (stkL K) [] R -[tm]->* c -> cfgR l n (enc (2 :: D)) R -[tm]->+ c.
Proof.
  intros E W. eapply progress_evstep_trans; [exact (st_gadgetr l n (enc D) R)|]. eapply evstep_trans; [|exact W].
  pose proof (dsc_under [1] D []) as U. pose proof (pass_run D [1] (base l (3 + n)) R) as P. rewrite E in U. cbn [app] in U. rewrite U in P. exact P.
Qed.
(* The two tails that come back, and the tails that hold the last two digits lo and 0. *)
Lemma pass_side K D D' c T : c = 0 \/ T = tE \/ T = t1 -> dfull K D = Some (D', c) -> pass_by K D T = Some (D', T, c).
Proof.
  intros HT H. unfold dfull in H. unfold pass_by. destruct (dsc K D) as [D1|[|[|f] [|b K1]]|]; try discriminate; injection H as <- <-; destruct HT as [HT|[->| ->]]; try discriminate; cbn [at_tail]; rewrite ?rev_once; reflexivity.
Qed.
Lemma pass_tail K B lo D' c : lo <= 2 -> dfull K (B ++ [lo; 0]) = Some (D', c) ->
  exists B' lo', D' = B' ++ [lo'; 0] /\ lo' <= 2 /\ (K <> [] -> pass_by K B (tailOf lo) = Some (B', tailOf lo', c)).
Proof.
  intros Hl H. unfold dfull in H. rewrite dsc_app in H. unfold pass_by. destruct (dsc K B) as [D1|K1|] eqn:E; [injection H as <- <-; exists D1, lo; auto| |discriminate].
  pose proof (fun N => dsc_ne _ _ _ N E) as N1. destruct lo as [|[|[|lo]]]; [| | |lia].
  - injection H as <- <-. exists (rev K1), 1. split; [cbn [rev]; rewrite <- app_assoc; reflexivity|]. split; [lia|]. intro N. destruct K1; [destruct (N1 N eq_refl)|cbn [at_tail tailOf]; rewrite rev_once; reflexivity].
  - injection H as <- <-. exists (rev K1), 2. split; [cbn [rev]; rewrite <- app_assoc; reflexivity|]. split; [lia|]. intro N. destruct K1; [destruct (N1 N eq_refl)|cbn [at_tail tailOf]; rewrite rev_once; reflexivity].
  - destruct K1 as [|[|p] K1]; [discriminate|destruct K1 as [|b K1]; [discriminate|]|cbn [dsc Nat.leb Nat.sub] in H; rewrite Nat.sub_0_r in H]; injection H as <- <-;
      [exists (rev (1 :: S b :: K1)), 1|exists (rev (p :: K1)), 0]; (split; [cbn [rev]; rewrite ?rev_append_rev, <- !app_assoc; reflexivity|split; [lia|intros _; cbn [at_tail tailOf]; rewrite rev_once; reflexivity]]).
Qed.
(* B' turns the pass. Every other letter hands its carry to the left and leaves a low digit that can take one from the right. *)
Lemma push_letter x b K D : x <> pBp -> dsc (b :: K) (pdig x ++ D) = dsc (rev (pdig (pre x)) ++ (if cy x then S b else b) :: K) D.
Proof. intro H. destruct x; try congruence; reflexivity. Qed.
(* A ROUND OF LETTERS is the pass over their digits. *)
Theorem word_pass w : forall K, K <> [] -> dfull K (dg w ++ [0]) = let '(w', c, e) := rnd w in Some (addLast c (rev K) ++ dg w' ++ [0], if e then 4 else 0).
Proof.
  unfold dfull. induction w as [|x w IH]; intros [|b K] N; [destruct (N eq_refl)| |destruct (N eq_refl)|].
  - cbn [dg app rnd rndc]. unfold rnd. cbn [rndc]. cbn [rev]. rewrite addLast_snoc. cbn. rewrite <- app_assoc. reflexivity.
  - destruct (ps_eq_dec x pBp) as [->|Hx]; [cbn [dg pdig app dsc Nat.leb Nat.sub rnd rndc]; unfold rnd; cbn [rndc addLast dg pdig app]; rewrite rev_append_rev; reflexivity|].
    cbn [dg]. rewrite <- app_assoc, push_letter, IH by (exact Hx || destruct x; discriminate). unfold rnd. rewrite rndc_cons by exact Hx. destruct (rndc true w) as [[w' c] e].
    rewrite rev_app_distr, rev_involutive, inc_pair by exact Hx. cbn [rev dg]. rewrite addLast_snoc, <- !app_assoc. reflexivity.
Qed.
Lemma word_from H w K : Forall (fun x => x <= 1) H -> rev H ++ K <> [] ->
  dfull K (H ++ dg w ++ [0]) = let '(w', c, e) := rnd w in Some (addLast c (rev K ++ H) ++ dg w' ++ [0], if e then 4 else 0).
Proof.
  intros HH N. transitivity (dfull (rev H ++ K) (dg w ++ [0])); [unfold dfull; rewrite (dsc_push H HH); reflexivity|]. rewrite (word_pass w _ N), rev_app_distr, rev_involutive. reflexivity.
Qed.
Lemma carry_head c H Y : inc_head (addLast c (1 :: H) ++ Y) = addLast c (2 :: H) ++ Y.
Proof. rewrite inc_head_addLast. reflexivity. Qed.
Theorem bridge H w T : Forall (fun x => x <= 1) H -> T = tE \/ T = t1 ->
  roundT (2 :: H ++ dg w ++ [0]) T =
  let '(w', c, e) := rnd w in Some (addLast c (2 :: H) ++ dg w' ++ [0], T, if e then 4 else 0).
Proof.
  intros HH HT. pose proof (word_from H w [1] HH ltac:(intro E; apply app_eq_nil in E as [_ E]; discriminate)) as P. destruct (rnd w) as [[w' c] e].
  rewrite <- carry_head. cbn [roundT]. unfold sweep. rewrite (pass_side [1] _ _ _ T (or_intror HT) P). reflexivity.
Qed.
Theorem bridgeR en H w : Forall (fun x => x <= 1) H -> endingOK en (length w) ->
  let '(w', c, e) := rnd w in roundR (regD en (2 :: H) w) (regD en (addLast c (2 :: H)) w') (if e then 4 else 0).
Proof.
  intros HH HE. unfold roundR. destruct en as [T|]; cbn [regD fst snd endingOK] in *; [pose proof (bridge H w T HH HE) as B; destruct (rnd w) as [[w' c] e]; exact B|].
  destruct (exists_last (l := w) ltac:(intros ->; cbn in HE; lia)) as (u & x & ->). pose proof (word_from H (u ++ [x]) [1] HH ltac:(intro E; apply app_eq_nil in E as [_ E]; discriminate)) as P.
  pose proof (rndc_len true (u ++ [x])) as L. fold (rnd (u ++ [x])) in L. destruct (rnd (u ++ [x])) as [[w' c] e]. cbn [fst] in L. rewrite length_app in L. cbn [length] in L.
  destruct (exists_last (l := w') ltac:(intros ->; cbn in L; lia)) as (u' & x' & ->). unfold vtail. rewrite !removelast_snoc, !last_snoc.
  rewrite !dg_app in P. cbn [dg app] in P. rewrite !app_nil_r, !pdig_hl in P.
  destruct (pass_tail [1] (H ++ dg u ++ [phi_ x]) (plo x) _ _ ltac:(destruct x; cbn; lia) ltac:(rewrite <- P; f_equal; rewrite <- !app_assoc; reflexivity)) as (B' & lo & E & _ & R).
  assert (E' : ((addLast c (1 :: H) ++ dg u' ++ [phi_ x']) ++ [plo x']) ++ [0] = (B' ++ [lo]) ++ [0]) by (rewrite <- !app_assoc in *; exact E).
  apply app_inv_tail, app_inj_tail in E' as [<- <-]. rewrite <- carry_head. cbn [app roundT]. unfold sweep. rewrite (R ltac:(discriminate)). reflexivity.
Qed.
