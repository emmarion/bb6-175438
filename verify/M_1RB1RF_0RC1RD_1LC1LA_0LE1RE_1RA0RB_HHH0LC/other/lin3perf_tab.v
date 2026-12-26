From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Lia List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e37_lean lin3e83_law lin3e108_l1s lin3e51_vseg lin3e123_chk lin3e331_unit lin3e331_pack lin3e332_fast lin3e332_schedule lin3perf_tok.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
(* The class test kobsb over pack over schedule, run on descriptions of the numbers:
   A6 k: the number 6 * LpF k;  AI r lo hi: residue r mod 4 and lo * 2^E <= v <= hi * 2^E;  AT: nothing known. *)
Inductive av := A6 (k : nat) | AI (r lo hi : Z) | AT.
Inductive asg := ASG (a : av) | ASD (q m : nat).
Inductive aob := AFull (g : av) (gs : list av) | ALean (K jj : nat) (t2 g : av) (gs : list av).
Section Tab.
Variable ka : nat.
Hypothesis Hp : 200 <= pK ka.
Hypothesis HK : 0 <= 320 * uK ka + 103 <= 2 ^ 100.
Hypothesis HA : 0 <= 1479 * cqK ka.
Variable nl : nat.
Let E := EB (pK ka).
Definition Rv (v : N) (a : av) : Prop :=
  match a with
  | A6 k => v = (6 * lin3e0_fastphi.LpF k)%N
  | AI r lo hi => Z.of_N v mod 4 = r /\ lo * 2 ^ E <= Z.of_N v <= hi * 2 ^ E
  | AT => True
  end.
Lemma S_big : 2 ^ 100 <= 2 ^ E.
Proof. apply Z.pow_le_mono_r; unfold E, EB; lia. Qed.
(* one token t: t - 2, (14 - t) / 3 and g - 4 (t - 14) / 3 - 12 *)
Variable tm : Z.
Hypothesis Htm : tm = tmod ka.
Definition aemit (x : option (Z * Z)) : av :=
  match x with Some (lo, hi) => if 2 <=? lo then AI ((tm + 10) mod 4) (lo - 1) hi else AT | None => AT end.
Definition along (x : option (Z * Z)) : av :=
  match x with Some (lo, hi) => if hi <=? -1 then AI ((14 - tm) mod 12 / 3) (- hi / 3) (- lo / 3 + 2) else AT | None => AT end.
Definition ashort (h : av) (x : option (Z * Z)) : av :=
  match h, x with
  | AI r a b, Some (lo, hi) =>
      let l := a - 4 * hi / 3 - 2 in if 0 <=? l then AI r l (b - 4 * lo / 3 + 1) else AT
  | _, _ => AT
  end.
Lemma aemit_ok t x : Rt ka t x -> Rv (Z.to_N (t - 2)) (aemit x).
Proof.
  destruct x as [[lo hi]|]; [|intros _; exact I]. cbn [Rt aemit]. rewrite <- Htm. intros [[H1 H2] H3].
  destruct (2 <=? lo) eqn:C; [|exact I]. apply Z.leb_le in C. pose proof S_big as SB. fold E in H1, H2. cbn [Rv].
  set (S := 2 ^ E) in *. clearbody S. assert (2 * S <= lo * S) by (apply Z.mul_le_mono_nonneg_r; lia).
  rewrite Z2N.id by lia. clear - H1 H2 H3 SB. split; [|lia]. pose proof (Z.div_mod t 12 ltac:(lia)). lia.
Qed.
Lemma along_ok t x : Rt ka t x -> Rv (Z.to_N ((14 - t) / 3)) (along x).
Proof.
  destruct x as [[lo hi]|]; [|intros _; exact I]. cbn [Rt along]. rewrite <- Htm. intros [[H1 H2] H3].
  destruct (hi <=? -1) eqn:C; [|exact I]. apply Z.leb_le in C. pose proof S_big as SB. fold E in H1, H2. cbn [Rv].
  set (S := 2 ^ E) in *. clearbody S. assert (hi * S <= -1 * S) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (3 * (- hi / 3) * S <= - hi * S) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (- lo * S <= (3 * (- lo / 3) + 2) * S) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (0 <= (14 - t) / 3) by (apply Z.div_pos; lia).
  rewrite Z2N.id by assumption. split.
  - clear - H3. pose proof (Z.div_mod t 12 ltac:(lia)). lia.
  - generalize dependent (- hi / 3). generalize dependent (- lo / 3). intros a Ha b Hb. clear - H1 H2 Ha Hb SB. split; lia.
Qed.
Lemma ashort_ok h a t x : Rv h a -> Rt ka t x -> Rv (Z.to_N (Z.of_N h - 4 * ((t - 14) / 3) - 12)) (ashort a x).
Proof.
  destruct a as [k|r la ha|]; [intros _ _; exact I| |intros _ _; exact I]. destruct x as [[lo hi]|]; [|intros _ _; exact I].
  cbn [Rt ashort Rv]. rewrite <- Htm. intros [G1 [G2 G3]] [[H1 H2] H3]. cbv zeta.
  destruct (0 <=? la - 4 * hi / 3 - 2) eqn:C; [|exact I]. apply Z.leb_le in C. pose proof S_big as SB. fold E in H1, H2. cbn [Rv].
  set (S := 2 ^ E) in *. clearbody S.
  assert (A1 : 4 * hi * S <= (3 * (4 * hi / 3) + 2) * S) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (A2 : 3 * (4 * lo / 3) * S <= 4 * lo * S) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (A3 : 0 * S <= (la - 4 * hi / 3 - 2) * S) by (apply Z.mul_le_mono_nonneg_r; lia).
  generalize dependent (4 * hi / 3). generalize dependent (4 * lo / 3). intros a A2 b C A1 A3.
  assert (Q : 3 * ((t - 14) / 3) <= t - 14 <= 3 * ((t - 14) / 3) + 2) by lia. generalize dependent ((t - 14) / 3). intros q Q.
  assert (B1 : (la - b - 2) * S <= Z.of_N h - 4 * q - 12) by (clear - G2 H2 A1 Q SB; lia).
  assert (B2 : Z.of_N h - 4 * q - 12 <= (ha - a + 1) * S) by (clear - G3 H1 A2 Q SB; lia).
  rewrite Z2N.id by lia. split; [|split; assumption]. clear - G1. lia.
Qed.
(* the tests *)
Definition agap (a : av) (rho : nat) (blo bhi : Z) : bool :=
  match a with
  | AI r lo hi => (r =? Z.of_nat rho) && (E <=? blo) && (E <=? bhi) && (Z.shiftl 1 (blo - E) <=? lo) && (hi <? Z.shiftl 1 (bhi - E))
  | _ => false
  end.
Lemma agap_ok v a rho blo bhi : Rv v a -> agap a rho blo bhi = true -> gapb v rho blo bhi = true.
Proof.
  destruct a as [k|r lo hi|]; [discriminate| |discriminate]. cbn [Rv agap]. intros [H1 [H2 H3]] H. bz. apply Z.eqb_eq in H. apply Z.ltb_lt in H0.
  rewrite Z.shiftl_1_l in *. pose proof S_big as SB. assert (E0 : 0 <= E) by (unfold E, EB; lia).
  assert (P1 : 2 ^ blo <= Z.of_N v).
  { replace blo with ((blo - E) + E) by ring. rewrite Z.pow_add_r by lia. apply Z.le_trans with (lo * 2 ^ E); [apply Z.mul_le_mono_nonneg_r; lia|exact H2]. }
  assert (P2 : Z.of_N v < 2 ^ bhi).
  { replace bhi with ((bhi - E) + E) by ring. rewrite Z.pow_add_r by lia. apply Z.le_lt_trans with (hi * 2 ^ E); [exact H3|apply Z.mul_lt_mono_pos_r; lia]. }
  assert (P0 : 0 < 2 ^ blo) by (apply Z.pow_pos_nonneg; lia).
  assert (V : (0 < v)%N) by lia.
  unfold gapb. apply andb_true_iff; split; [apply andb_true_iff; split; [apply andb_true_iff; split; [apply andb_true_iff; split|]|]|].
  - apply Nat.eqb_eq. lia.
  - apply N.ltb_lt. exact V.
  - apply Z.leb_le. lia.
  - apply Z.leb_le. replace blo with (Z.of_N (Z.to_N blo)) by lia. apply N2Z.inj_le. apply N.log2_le_pow2; [exact V|].
    apply N2Z.inj_le. rewrite N2Z.inj_pow. replace (Z.of_N (Z.to_N blo)) with blo by lia. exact P1.
  - apply Z.leb_le. rewrite N.size_log2 by lia. replace bhi with (Z.of_N (Z.to_N bhi)) by lia. apply N2Z.inj_le. apply N.le_succ_l.
    apply N.log2_lt_pow2; [exact V|]. apply N2Z.inj_lt. rewrite N2Z.inj_pow. replace (Z.of_N (Z.to_N bhi)) with bhi by lia. exact P2.
Qed.
Definition Rs (s : seg) (a : asg) : Prop :=
  match s, a with SG h, ASG x => Rv h x | SD q m, ASD q' m' => q = q' /\ m = m' | _, _ => False end.
Definition a6is (a : av) (n : N) : bool := match a with A6 k => (N.of_nat k =? n)%N | _ => false end.
Fixpoint asegs (fuel : nat) (ss0 : list asg) (ss : list sgb) : bool :=
  match fuel with
  | O => false
  | S f =>
    match ss with
    | [] => match ss0 with [] => true | _ => false end
    | GBm rho blo bhi :: r => match ss0 with ASG h :: t => agap h rho blo bhi && asegs f t r | _ => false end
    | DBt q0 n :: r =>
        if (n =? 0)%N then asegs f ss0 r else
        match ss0 with
        | ASG h :: t => a6is h (q0 + n - 1) && asegs f t (DBt q0 (n - 1) :: r)
        | ASD a m :: t => (N.of_nat m <=? n)%N && (N.of_nat a =? q0 + (n - N.of_nat m))%N && asegs f t (DBt q0 (n - N.of_nat m) :: r)
        | [] => false
        end
    end
  end.
Lemma asegs_ok f : forall ss0 as0 ss, Forall2 Rs ss0 as0 -> asegs f as0 ss = true -> segsS f ss0 ss = true.
Proof.
  induction f as [|f IH]; intros ss0 as0 ss R H; [discriminate|]. cbn [asegs segsS] in *.
  destruct ss as [|[rho blo bhi|q0 n] r].
  - inversion R; subst; [reflexivity|discriminate].
  - inversion R as [|s a ss1 as1 Rh Rr]; subst; [discriminate|]. destruct a as [x|q' m']; [|discriminate]. destruct s as [h|q m]; [|destruct Rh].
    apply andb_prop in H as [H1 H2]. rewrite (agap_ok _ _ _ _ _ Rh H1), (IH _ _ _ Rr H2). reflexivity.
  - destruct (n =? 0)%N; [exact (IH _ _ _ R H)|].
    inversion R as [|s a ss1 as1 Rh Rr]; subst; [discriminate|]. destruct a as [x|q' m']; destruct s as [h|q m]; try destruct Rh.
    + apply andb_prop in H as [H1 H2]. rewrite (IH _ _ _ Rr H2). destruct x as [k|? ? ?|]; try discriminate. apply N.eqb_eq in H1.
      cbn [Rs Rv] in Rh. rewrite Rh, <- H1, Nat2N.id, N.eqb_refl. reflexivity.
    + subst. apply andb_prop in H as [H1 H2]. rewrite H1, (IH _ _ _ Rr H2). reflexivity.
Qed.
Definition akob := (list asg * av)%type.
Definition Rk (o : kob) (a : akob) : Prop := match o with KA ss0 g => Forall2 Rs ss0 (fst a) /\ Rv g (snd a) | KB _ _ => False end.
Definition akobb (o : akob) (x : itb) : bool :=
  match x with
  | JOc (OAb ss rho blo bhi) => asegs (2 * length (fst o) + 2 * length ss + 4) (fst o) ss && agap (snd o) rho blo bhi
  | _ => false
  end.
Fixpoint akobsb (os : list akob) (xs : list itb) : bool :=
  match os, xs with [], [] => true | o :: os', x :: xs' => akobb o x && akobsb os' xs' | _, _ => false end.
Lemma F2_len {X Y} (R : X -> Y -> Prop) l l' : Forall2 R l l' -> length l = length l'.
Proof. induction 1; cbn; congruence. Qed.
Lemma akobsb_ok os aos : Forall2 Rk os aos -> forall xs, akobsb aos xs = true -> kobsb os xs = true.
Proof.
  induction 1 as [|o a os aos Rh Rr IH]; intros [|x xs] H; try discriminate; [reflexivity|]. cbn [akobsb kobsb] in *.
  apply andb_prop in H as [H1 H2]. rewrite (IH _ H2), andb_true_r. destruct o as [ss0 g|? ?]; [|destruct Rh]. destruct Rh as [R1 R2]. destruct a as [as0 b].
  destruct x as [[ss rho blo bhi| |]|]; try discriminate. cbn [akobb kobb fst snd] in *. apply andb_prop in H1 as [H3 H4].
  rewrite (F2_len _ _ _ R1), (asegs_ok _ _ _ _ R1 H3), (agap_ok _ _ _ _ _ R2 H4). reflexivity.
Qed.
(* pack *)
Definition apackA gs p g : akob := (map ASG gs ++ [ASD 1 (p - 1); ASD 0 1], g).
Definition alean (k j : nat) (t2 : av) : list av := map (fun i => A6 (k + i)) (rev (seq 1 j)) ++ [t2; A6 k].
Lemma F2_segs gs ags : Forall2 Rv gs ags -> Forall2 Rs (map SG gs) (map ASG ags).
Proof. induction 1; cbn [map]; constructor; assumption. Qed.
Lemma apackA_ok gs ags p g a : Forall2 Rv gs ags -> Rv g a -> Rk (packA gs p g) (apackA ags p a).
Proof.
  intros H1 H2. split; [|exact H2]. cbn [apackA fst]. apply Forall2_app; [apply F2_segs, H1|]. unfold unit_segs. repeat constructor.
Qed.
Lemma alean_ok k j t t2 : Rv (t - 2)%N t2 -> Forall2 Rv (fast_lean k j t) (alean k j t2).
Proof.
  intro H. unfold fast_lean, alean. apply Forall2_app; [|repeat constructor; assumption].
  induction (rev (seq 1 j)) as [|i l IH]; cbn [map]; constructor; [reflexivity|exact IH].
Qed.
Definition Ro (o : obL) (a : aob) : Prop :=
  match o, a with
  | OFull x, AFull g' gs' => Rv (fst x) g' /\ Forall2 Rv (snd x) gs'
  | OLean k j t g gs, ALean k' j' t' g' gs' => k = k' /\ j = j' /\ Rv (t - 2)%N t' /\ Rv g g' /\ Forall2 Rv gs gs'
  | _, _ => False
  end.
Fixpoint apack (pre : list av) (os : list aob) : option (list akob * list av) :=
  match os with
  | [] => Some ([], pre)
  | AFull g gs :: tl => match apack gs tl with Some (ks, post) => Some (apackA pre (PK ka) g :: ks, post) | None => None end
  | ALean O _ _ _ _ :: _ => None
  | ALean (S k) j t g gs :: tl =>
      match apack gs tl with Some (ks, post) => Some (apackA (pre ++ alean (S k) j t) (S k) g :: ks, post) | None => None end
  end.
Lemma apack_ok os aos : Forall2 Ro os aos -> forall pre apre ks' post', Forall2 Rv pre apre -> apack apre aos = Some (ks', post') ->
  exists ks post, pack ka pre os = Some (ks, post) /\ Forall2 Rk ks ks' /\ Forall2 Rv post post'.
Proof.
  induction 1 as [|o a os aos Rh Rr IH]; intros pre apre ks' post' Rp H.
  - injection H as <- <-. exists (@nil kob), pre. split; [reflexivity|]. split; [constructor|exact Rp].
  - destruct o as [[g gs]|k j t g gs], a as [g' gs'|k' j' t' g' gs']; try destruct Rh as []; cbn [Ro fst snd] in *; cbn [apack pack] in *.
    + destruct (apack gs' aos) as [[ks1 p1]|] eqn:EA; [|discriminate]. injection H as <- <-.
      destruct (IH gs gs' ks1 p1 ltac:(assumption) EA) as (ks & post & -> & K1 & K2). do 2 eexists. split; [reflexivity|]. split; [|exact K2].
      constructor; [apply apackA_ok; assumption|exact K1].
    + match goal with X : _ /\ _ /\ _ /\ _ |- _ => destruct X as (-> & R1 & R2 & R3) | X : _ /\ _ /\ _ |- _ => destruct X as (R1 & R2 & R3) end.
      subst. destruct k' as [|k]; [discriminate|].
      destruct (apack gs' aos) as [[ks1 p1]|] eqn:EA; [|discriminate]. injection H as <- <-.
      destruct (IH gs gs' ks1 p1 R3 EA) as (ks & post & -> & K1 & K2). do 2 eexists. split; [reflexivity|]. split; [|exact K2].
      constructor; [apply apackA_ok; [apply Forall2_app; [exact Rp|apply alean_ok; exact R1]|exact R2]|exact K1].
Qed.
(* schedule *)
Definition tk (lt : list (Z * Z)) (i j : nat) : option (Z * Z) := tokI ka lt i j.
Lemma tk_ok i j : Rt ka (quick ka i j) (tk (ladT nl) i j).
Proof. apply tokI_ok; assumption. Qed.
Definition asend lt i j : av := aemit (tk lt i j).
Definition adrop lt (i n : nat) G (k : nat) : list av := map (asend lt i) (seq (2 + k) (n - k)) ++ skipn (k - n) [G].
Definition ahd (l : list av) : av := match l with a :: _ => a | [] => AT end.
Definition aS lt (i n m k : nat) G : aob :=
  let t := tk lt (i + 2) (m + 3) in let rest := adrop lt i n G (S m) in
  ALean k (PK ka - k - 1) (aemit t) (ashort (ahd rest) t) (tl rest).
Definition aL lt (i n m : nat) G : aob := AFull (along (tk lt (i + 2) (m + 3))) (map (asend lt i) (seq (m + 3) (n - S m)) ++ [G]).
Fixpoint asched lt (i n : nat) G os (ms : list (nat * option nat)) : list aob :=
  match ms with
  | [] => os
  | (m, b) :: rest => let o := match b with None => aL lt i n m G | Some k => aS lt i n m k G end in asched lt (i + 2)%nat (m + 1)%nat (A6 (PK ka)) (o :: os) rest
  end.
Lemma asend_ok i l : Forall2 Rv (map (send ka i) l) (map (asend (ladT nl) i) l).
Proof. induction l as [|j l IH]; cbn [map]; constructor; [apply aemit_ok, tk_ok|exact IH]. Qed.
Lemma skipn1 G a k : Rv G a -> Forall2 Rv (skipn k [G]) (skipn k [a]).
Proof. intro H. destruct k as [|[|k]]; cbn; repeat constructor; assumption. Qed.
Lemma aS_ok i n m k G a : Rv G a -> Ro (short_unit ka i n m k G) (aS (ladT nl) i n m k a).
Proof.
  intro H. unfold short_unit, aS. cbv zeta. cbn [Ro]. pose proof (tk_ok (i + 2) (m + 3)) as T.
  assert (D : Forall2 Rv (drop ka i n G (S m)) (adrop (ladT nl) i n a (S m))) by (apply Forall2_app; [apply asend_ok|apply skipn1, H]).
  split; [reflexivity|]. split; [reflexivity|]. split; [|split].
  - replace (Z.to_N (quick ka (i + 2) (m + 3)) - 2)%N with (Z.to_N (quick ka (i + 2) (m + 3) - 2)) by lia. apply aemit_ok, T.
  - apply ashort_ok; [|exact T]. inversion D; [exact I|assumption].
  - inversion D; [constructor|assumption].
Qed.
Lemma aL_ok i n m G a : Rv G a -> Ro (OFull (long_unit ka i n m G)) (aL (ladT nl) i n m a).
Proof.
  intro H. split; cbn [long_unit fst snd]; [apply along_ok, tk_ok|]. apply Forall2_app; [apply asend_ok|repeat constructor; exact H].
Qed.
Lemma asched_ok ms : forall i n G a os aos, Rv G a -> Forall2 Ro os aos -> Forall2 Ro (schedule ka i n G os ms) (asched (ladT nl) i n a aos ms).
Proof.
  induction ms as [|[m [k|]] ms IH]; intros i n G a os aos H R; cbn [schedule asched]; [exact R| |].
  - apply IH; [reflexivity|]. constructor; [apply aS_ok; exact H|exact R].
  - apply IH; [reflexivity|]. constructor; [apply aL_ok; exact H|exact R].
Qed.
(* the whole table; both tables end with one more unit *)
Definition atable lt (apre : list av) (i n : nat) (ms : list (nat * option nat)) (ag : av) (xs : list itb) : bool :=
  match apack apre (asched lt i n (A6 (PK ka)) [] ms) with
  | Some (ks, gs) => akobsb (ks ++ [apackA gs (PK ka) ag]) xs
  | None => false
  end.
Theorem atable_ok pre apre i n ms g ag xs : Forall2 Rv pre apre -> Rv g ag -> atable (ladT nl) apre i n ms ag xs = true ->
  match pack ka pre (schedule ka i n (L6K ka) [] ms) with
  | Some (ks, gs) => kobsb (ks ++ [packA gs (PK ka) g]) xs
  | None => false
  end = true.
Proof.
  intros H1 H2 H. unfold atable in H. destruct (apack apre _) as [[ks' gs']|] eqn:EA; [|discriminate].
  destruct (apack_ok _ _ (asched_ok ms i n (L6K ka) (A6 (PK ka)) [] [] eq_refl (Forall2_nil _)) _ _ _ _ H1 EA) as (ks & gs & -> & K1 & K2).
  refine (akobsb_ok _ _ _ xs H). apply Forall2_app; [exact K1|]. constructor; [apply apackA_ok; assumption|constructor].
Qed.
End Tab.
