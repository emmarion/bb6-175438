(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c4_to_r14_win d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e15_to_e17_bval e19_to_e29_pass e9_to_e16_pi
 r_to_t_count.
From L3 Require lin3e19_can.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e22_climb.
Import lin3e15_cross lin3k_phi lin3b1_jump lin3r14_win lin3r20_round lin3r20_jumpc lin3s7_blk lin3e15_psi lin3e17_abs lin3e17_val lin3e19_step lin3e19_chain lin3e19_can.
Notation p4 k := (4 ^ N.of_nat k).
Definition exitW (X : list ps) : list ps := removelast X ++ [pinc (lastP X); pB].
Lemma isS_complete w : okG w -> isS (okGS w) = true.
Proof. intro H. destruct (lin3s7_blk.okGS_complete w H) as (l & sl & E). rewrite E. reflexivity. Qed.
Lemma tchk_N P T : T mod 4 = 0 -> T < p4 (S P) -> tchk P (Z.of_N T) = true.
Proof.
  intros H4 Hlt. unfold tchk. rewrite N2Z.id.
  apply andb_true_intro; split; [apply andb_true_intro; split|]; [apply Z.leb_le; lia | apply N.eqb_eq; exact H4 | apply N.ltb_lt; exact Hlt].
Qed.
Lemma landF_gen P T : T mod 4 = 0 -> T < p4 (S P) -> okW (lowW T P) ->
  landF P (Z.of_N T) = Some (exitW (lowW T P)).
Proof.
  intros H4 Hlt Hok. unfold landF. cbv zeta. rewrite !lin3z09_word.lowDigits_eq, N2Z.id.
  rewrite (tchk_N P T H4 Hlt), (isS_complete _ (okW_okG _ Hok)). reflexivity.
Qed.
Fixpoint CL (n M : nat) (T : N) : Prop :=
  match n with
  | O => True
  | S n' => T mod 4 = 0 /\ T < p4 (S M) /\ okW (lowW T M) /\
            match n' with
            | O => True
            | S _ => 2 * p4 (S n') <= 4 * T /\ CL n' (S M) (4 * T - 2 * p4 (S n'))
            end
  end.
Fixpoint ZF (n M : nat) (T : N) : list ps :=
  match n with
  | O => []
  | S n' => match n' with O => exitW (lowW T M) | S _ => ZF n' (S M) (4 * T - 2 * p4 (S n')) end
  end.
Lemma six_LpN n : 6 * LpN n + 2 = 2 * p4 (S n).
Proof. pose proof (lin3e0_fastphi.LpN_q n). lia. Qed.
(* Once we have landed, the rest of the train depends only on T.
   In particular the first landing need not use the ordinary low word. *)
Definition ClimbRun n M T := forall w G Tz, 6 <= G ->
  (Tz - Z.of_N (G - 2) = Z.of_N T)%Z -> absF M Tz w G (dtsN n) = Some (ZF n M T, 2).
Lemma climb_cons n M T Z :
  landF M (Z.of_N T) = Some Z -> 2 * p4 (S (S n)) <= 4 * T ->
  ClimbRun (S n) (S M) (4 * T - 2 * p4 (S (S n))) -> ClimbRun (S (S n)) M T.
Proof.
  intros Hit Hge Tail w G Tz HG ET.
  cbn [dtsN]. rewrite !lin3e0_fastphi.LpF_eq. cbn [absF].
  pose proof (LpN_pos n). pose proof (LpN_S n).
  assert (B : ((6 <=? G) && (4 <=? 6 * LpN (S n)))%bool = true)
    by (apply andb_true_intro; split; apply N.leb_le; lia).
  rewrite B, ET, Hit.
  change (ZF (S (S n)) M T) with (ZF (S n) (S M) (4*T-2*p4 (S (S n)))).
  specialize (Tail Z (6 * LpN (S n) - 4) (4 * Z.of_N T - 8)%Z ltac:(lia)).
  cbn [dtsN] in Tail. rewrite lin3e0_fastphi.LpF_eq in Tail. apply Tail.
  pose proof (six_LpN (S n)). lia.
Qed.
Theorem absF_CL n : forall M T, (1 <= n)%nat -> CL n M T -> ClimbRun n M T.
Proof.
  induction n as [|n IH]; intros M T Hn HC; [lia|].
  cbn [CL] in HC. destruct HC as (H4 & Hlt & Hok & HC).
  pose proof (landF_gen M T H4 Hlt Hok) as Hit. destruct n as [|n].
  - intros w G Tz HG ET. cbn [dtsN]. rewrite lin3e0_fastphi.LpF_eq. cbn [absF].
    rewrite (proj2 (N.leb_le _ _) HG), ET, Hit. reflexivity.
  - destruct HC as [Hge HC]. exact (climb_cons n M T _ Hit Hge (IH _ _ ltac:(lia) HC)).
Qed.
Theorem abs_CL n M T w G : (1 <= n)%nat -> (2 <= M)%nat -> 6 <= G ->
  (Ev w - Z.of_N (G - 2) = Z.of_N T)%Z -> CL n M T -> Abs M w G (dtsN n) (ZF n M T) 2.
Proof.
  intros Hn HM HG ET HC. apply absF_ok; [exact HM | exact (absF_CL n M T Hn HC w G _ HG ET)].
Qed.
Fixpoint repCA (m : nat) : list ps := match m with O => [] | S m' => [pC; pA] ++ repCA m' end.
Lemma NF_repCA m : NF (repCA m).
Proof. induction m as [|m IH]; [constructor|]. cbn [repCA app]. repeat constructor. exact IH. Qed.
Lemma repCA_length m : length (repCA m) = (2 * m)%nat.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [repCA app length]. lia. Qed.
Lemma lowW_Tv w : NF w -> lowW (Tv w) (length w) = w.
Proof. intro H. exact (lowW_eq (length w) [] w H eq_refl). Qed.
Theorem cl_C n : forall M u, NF u -> okW (u ++ [pB] ++ repeat pD (S n)) ->
  length (u ++ [pB] ++ repeat pD (S n)) = M ->
  CL (S n) M (Tv (u ++ [pB] ++ repeat pD (S n))) /\
  ZF (S n) M (Tv (u ++ [pB] ++ repeat pD (S n))) = (u ++ repCA n) ++ [pB; pDp; pB].
Proof.
  induction n as [|n IH]; intros M u Hu Hok Hl.
  - set (w := u ++ [pB] ++ repeat pD 1) in *.
    assert (Hn : NF w) by (unfold w; apply NF_app; split; [exact Hu | repeat constructor]).
    cbn [CL ZF]. rewrite <- Hl, (lowW_Tv w Hn).
    split; [split; [apply Tv_mod4 | split; [pose proof (Tv_bnd w); lia | split; [exact Hok | exact I]]]|].
    unfold w, exitW. cbn [repeat repCA]. rewrite app_nil_r.
    replace (u ++ [pB] ++ [pD]) with ((u ++ [pB]) ++ [pD]) by (rewrite <- app_assoc; reflexivity).
    rewrite removelast_last, lastP_app, <- !app_assoc. reflexivity.
  - set (w := u ++ [pB] ++ repeat pD (S (S n))) in *.
    set (w' := (u ++ [pC; pA]) ++ [pB] ++ repeat pD (S n)).
    assert (Hn : NF w).
    { unfold w. apply NF_app; split; [exact Hu|]. apply NF_app; split; [repeat constructor | apply NF_repD]. }
    assert (Hok' : okW w').
    { exact (advance_BDD u (repeat pD n) Hu (NF_repD n) Hok). }
    assert (Hl' : length w' = S M).
    { unfold w', w in *. rewrite !length_app, !repeat_length in *. cbn [length] in *. lia. }
    assert (ET : Tv w' + 2 * p4 (S (S n)) = 4 * Tv w).
    { unfold w', w. rewrite !Tv_app, !Tv_repD, !length_app, !repeat_length. cbn [Tv tdg length].
      rewrite !pow4_S. change (4 ^ N.of_nat 0) with 1. pose proof (p4_pos n). lia. }
    assert (ET' : 4 * Tv w - 2 * p4 (S (S n)) = Tv w') by lia.
    destruct (IH (S M) (u ++ [pC; pA]) ltac:(apply NF_app; split; [exact Hu | repeat constructor]) Hok' Hl') as [IC IZ].
    fold w' in IC, IZ.
    change (ZF (S (S n)) M (Tv w)) with (ZF (S n) (S M) (4 * Tv w - 2 * p4 (S (S n)))).
    rewrite ET'. split.
    + change (CL (S (S n)) M (Tv w)) with
        (Tv w mod 4 = 0 /\ Tv w < p4 (S M) /\ okW (lowW (Tv w) M) /\
         2 * p4 (S (S n)) <= 4 * Tv w /\ CL (S n) (S M) (4 * Tv w - 2 * p4 (S (S n)))).
      assert (EL : lowW (Tv w) M = w) by (rewrite <- Hl; apply lowW_Tv; exact Hn).
      rewrite ET', EL.
      split; [apply Tv_mod4|]. split; [pose proof (Tv_bnd w) as B; rewrite Hl in B; lia|]. split; [exact Hok|].
      split; [lia | exact IC].
    + rewrite IZ. cbn [repCA]. rewrite <- !app_assoc. reflexivity.
Qed.
Lemma short_word W M T : (M<=W)%nat -> okW (lowW T W) -> okW (lowW T M).
Proof.
 intro L. induction L;[auto|]. intro H. exact (IHL (proj1 H)).
Qed.
Section Climb.
Variables (p M0 k0 jw t0 : nat) (x : N).
Hypothesis Hk0 : (1 <= k0)%nat.
Hypothesis Hkj : (k0 <= jw)%nat.
Hypothesis Hp : (2 * k0 + jw <= p)%nat.
Hypothesis HjM : (jw <= M0)%nat.
Hypothesis Hsz : 4 * N.of_nat (M0 + p) + 7 <= p4 k0.
Hypothesis Hx4 : x mod 4 = 0.
Hypothesis Hdj : (x / p4 jw) mod 4 <> 3.
Hypothesis Hwj : okW (lowW (p4 t0 * x) (jw + t0)).
(* A shorter register sees a suffix of the full word. The residue
   determines the last digits regardless of the unused width. *)
Definition ClimbAt (t n M : nat) (T : N) : Prop :=
  (t + n = p)%nat /\ (M <= M0 + t)%nat /\ T < p4 (S M) /\
  exists a b, T + p4 (S (S n)) * a = p4 t * x + 2 * p4 (S n) + p4 (S (S n)) * b.
Lemma climb_next t n M T : ClimbAt t (S n) M T -> 8 * p4 (S n) <= 15 * T ->
  2 * p4 (S n) <= 4 * T /\ ClimbAt (S t) n (S M) (4 * T - 2 * p4 (S n)) /\ 8 * p4 n <= 15 * (4 * T - 2 * p4 (S n)).
Proof.
  intros (Hs & HM & U & a & b & E) L. unfold ClimbAt. rewrite !pow4_S in *.
  split; [clear - L; lia|]. split; [|clear - L; lia]. split; [clear - Hs; lia|]. split; [clear - HM; lia|]. split; [clear - U L; lia|].
  exists (16 * a), (7 + 16 * b).
  replace (4 * p4 t * x) with (4 * (p4 t * x)) by ring.
  replace (4 * (4 * p4 n) * (16 * a)) with (4 * (4 * (4 * (4 * p4 n)) * a)) by ring.
  replace (4 * (4 * p4 n) * (7 + 16 * b)) with (112 * p4 n + 4 * (4 * (4 * (4 * p4 n)) * b)) by ring.
  clear - E L. lia.
Qed.
Lemma climb_tail t n M T : ClimbAt t n M T -> exists u v, T + u * p4 (S n) = p4 t * x + v * p4 (S n).
Proof. intros (_ & _ & _ & a & b & E). exists (4 * a), (2 + 4 * b). rewrite (pow4_S (S n)) in E. clear - E. lia. Qed.
Lemma climb_mod t n M T m : ClimbAt t n M T -> (m <= S n)%nat -> T mod p4 m = (p4 t * x) mod p4 m.
Proof.
  intros H J. destruct (climb_tail _ _ _ _ H) as (u & v & E). destruct (p4_div m (S n) J) as [c C].
  rewrite C, !N.mul_assoc in E. rewrite <- (N.Div0.mod_add T (u * c)), E, N.Div0.mod_add. reflexivity.
Qed.
Lemma climb_zero t m : (m <= S t)%nat -> (p4 t * x) mod p4 m = 0.
Proof.
  intro J. destruct (p4_div m (S t) J) as [c C]. rewrite pow4_S in C.
  pose proof (N.div_mod x 4 ltac:(clear; lia)) as D. rewrite Hx4, N.add_0_r in D. rewrite D.
  replace (p4 t * (4 * (x / 4))) with (4 * p4 t * (x / 4)) by ring. rewrite C.
  replace (c * p4 m * (x / 4)) with (c * (x / 4) * p4 m) by ring. apply N.Div0.mod_mul.
Qed.
Lemma climb_mod4 t n M T : ClimbAt t n M T -> T mod 4 = 0.
Proof. intro H. change 4 with (p4 1). rewrite (climb_mod t n M T 1 H), climb_zero by (clear; lia). reflexivity. Qed.
Lemma climb_D t n M T : ClimbAt t n M T -> (k0 <= t)%nat -> (k0 <= n)%nat -> okW (lowW T M).
Proof.
  intros H Ht Hn. pose proof (climb_mod t n M T (S k0) H ltac:(clear - Hn; lia)) as D. rewrite climb_zero in D by (clear - Ht; lia).
  apply N.Div0.mod_divides in D as [c D]. assert (Hd : N.divide (p4 (S k0)) T) by (exists c; rewrite D; ring). destruct H as (Hs & HM & _).
  apply (short_word _ _ T HM). apply (okW_low T (M0+t) k0 Hk0); [clear - HM HjM Hkj; lia| | |].
  - rewrite (digit_D T k0 Hd). clear; lia.
  - rewrite (lowW_D T k0 Hd). apply okW_repD.
  - clear - HM Hs Hsz. lia.
Qed.
(* The unknown prefix always has M0-jw digits. Establish room for it
   once on the initial window. Every subsequent shift merely appends Ds. *)
Definition seed_room := Tv (lowW (p4 t0 * x) (jw+t0)) + 4 * N.of_nat (M0+t0) + 7 <= p4 (S (jw+t0)).
Lemma climb_window t n M T : seed_room -> ClimbAt t n M T -> (t0 <= t)%nat -> (t < k0)%nat -> okW (lowW T M).
Proof.
  intros R H L K. pose proof (climb_mod t n M T (S (jw+t)) H) as Eq.
  destruct H as (Hs & HM & _). specialize (Eq ltac:(clear - Hp Hs K; lia)).
  apply (short_word _ _ T HM). clear HM M. set (M:=(M0+t)%nat).
  destruct (lowW_hi (M0-jw) (jw+t) T) as [u U].
  replace (M0 - jw + (jw + t))%nat with M in U by (unfold M;clear - HjM;lia).
  pose proof (NF_lowW T M) as F. pose proof (lowW_length T M) as W.
  rewrite U in F, W |- *. apply NF_app in F as [F _]. rewrite length_app, lowW_length in W.
  rewrite lin3r20_jumpc.lowW_mod, Eq, <- lin3r20_jumpc.lowW_mod.
  assert (Ea : (p4 t0 * x) mod 4 = 0) by (rewrite N.Div0.mul_mod, Hx4, N.mul_0_r; reflexivity).
  replace (p4 t * x) with (p4 (t - t0) * (p4 t0 * x)) by
    (rewrite N.mul_assoc, <- p4_add; replace (t - t0 + t0)%nat with t by (clear - L; lia); reflexivity).
  replace (jw + t)%nat with ((jw + t0) + (t - t0))%nat by (clear - L; lia).
  rewrite (lowW_shift _ _ _ Ea), app_assoc. apply okW_snocD.
  - apply NF_app. split; [exact F | apply NF_lowW].
  - exact (window_prefix u (p4 t0 * x) (M0+t0) (jw+t0) F ltac:(unfold M in W;clear - W;lia) Hwj R).
Qed.
Lemma regular_room : (t0 <= p)%nat -> seed_room.
Proof.
  intro L. apply top_space; [lia| |].
  - rewrite p4_add, (N.mul_comm (p4 jw)), N.Div0.div_mul_cancel_l by (pose proof (p4_pos t0); lia). exact Hdj.
  - pose proof (p4_mono k0 (jw+t0) ltac:(lia)). lia.
Qed.
Lemma climb_W t n M T : ClimbAt t n M T -> (t0 <= t)%nat -> (t < k0)%nat -> okW (lowW T M).
Proof.
  intros H L K. refine (climb_window _ _ _ _ _ H L K).
  apply regular_room. destruct H as [E _]. lia.
Qed.
Lemma climb_word t n M T : ClimbAt t n M T -> (n < t)%nat ->
  exists u, NF u /\ lowW T M = u ++ [pB] ++ repeat pD n /\ Tv (u ++ [pB] ++ repeat pD n) = T.
Proof.
  intros HS J. pose proof (climb_mod4 _ _ _ _ HS) as H4.
  pose proof (climb_zero t (S (S n)) ltac:(clear - J;lia)) as Z.
  destruct HS as (Hs & HM & U & a & b & E).
  assert (R:T mod p4 (S (S n)) = 2*p4 (S n)).
  { rewrite <- (N.Div0.mod_add T a), N.mul_comm, E.
    rewrite (N.mul_comm _ b), N.Div0.mod_add, N.Div0.add_mod, Z, N.add_0_l, N.Div0.mod_mod.
    apply N.mod_small. rewrite (pow4_S (S n)). pose proof (p4_pos (S n)) as D. clear - D. lia. }
  assert (L:(S n<=M)%nat).
  { destruct (Nat.lt_ge_cases M (S n)) as [Small|L]; [|exact L].
    pose proof (p4_mono (S M) (S n) Small) as B. rewrite N.mod_small in R by
      (rewrite (pow4_S (S n)); clear - U B;lia). clear - R U B. lia. }
  destruct (lowW_hi (M-S n) (S n) T) as [u Eu].
  replace (M-S n+S n)%nat with M in Eu by (clear - L;lia).
  rewrite (lin3r20_jumpc.lowW_mod T (S n)), R, lowW_S in Eu.
  rewrite N.div_mul in Eu by (pose proof (p4_pos (S n)) as P;clear - P;lia).
  rewrite (lowW_D _ n ltac:(exists 2;reflexivity)) in Eu.
  change (pairOf (2 mod 4)) with pB in Eu.
  exists u. assert (HN : NF u) by (pose proof (NF_lowW T M) as H; rewrite Eu in H; apply NF_app in H; tauto).
  split; [exact HN|]. split; [exact Eu|].
  change ([pB] ++ repeat pD n) with (pB :: repeat pD n). rewrite <- Eu.
  pose proof (Tv_lowW T M) as F. rewrite H4, (N.mod_small _ _ U) in F. clear - F; lia.
Qed.
Theorem climb_using (R : seed_room)
  t n M T : ClimbAt t n M T -> 8 * p4 n <= 15 * T -> (t0 <= t)%nat -> (k0 <= n)%nat ->
  CL n M T /\ exists u, NF u /\ ZF n M T = (u ++ repCA (k0 - 1)) ++ [pB; pDp; pB].
Proof.
  intros HS L Ht Hn. remember (n - k0)%nat as d eqn:Ed. assert (En : n = (k0 + d)%nat) by (clear - Ed Hn; lia). clear Ed Hn.
  revert n t M T En Ht HS L. induction d as [|d IH]; intros n t M T En Ht0 HS L.
  - assert (Hnt : (n < t)%nat) by (destruct HS as (Hs & _); clear - En Hk0 Hkj Hp Hs; lia).
    destruct (climb_word _ _ _ _ HS Hnt) as (u & Hu & Eu & ETv).
    assert (Hok : okW (lowW T M)) by (apply (climb_D _ _ _ _ HS); clear - En Hnt; lia).
    destruct n as [|n]; [clear - En Hk0; lia|]. rewrite Eu in Hok.
    destruct (cl_C n M u Hu Hok ltac:(rewrite <- Eu; apply lowW_length)) as [HC HZ].
    rewrite ETv in HC, HZ. split; [exact HC|]. exists u. split; [exact Hu|]. replace (k0 - 1)%nat with n by (clear - En; lia). exact HZ.
  - destruct n as [|[|n]]; [clear - En; lia|clear - En Hk0; lia|].
    destruct (climb_next _ _ _ _ HS L) as (Hge & HS' & L').
    destruct (IH (S n) (S t) (S M) _ ltac:(clear - En; lia) ltac:(clear - Ht0; lia) HS' L') as [HC' HZ'].
    split; [|exact HZ'].
    change (T mod 4 = 0 /\ T < p4 (S M) /\ okW (lowW T M) /\ 2 * p4 (S (S n)) <= 4 * T /\ CL (S n) (S M) (4 * T - 2 * p4 (S (S n)))).
    split; [exact (climb_mod4 _ _ _ _ HS)|]. split; [exact (proj1 (proj2 (proj2 HS)))|]. split; [|exact (conj Hge HC')].
    destruct (Nat.lt_ge_cases t k0) as [G|G]; [exact (climb_window _ _ _ _ R HS Ht0 G)|apply (climb_D _ _ _ _ HS G); clear - En; lia].
Qed.
Theorem climb_from t n M T : ClimbAt t n M T -> 8 * p4 n <= 15 * T -> (t0 <= t)%nat -> (k0 <= n)%nat ->
  CL n M T /\ exists u, NF u /\ ZF n M T = (u ++ repCA (k0 - 1)) ++ [pB; pDp; pB].
Proof.
  intros H L Q N. refine (climb_using _ t n M T H L Q N).
  apply regular_room. destruct H as [E _]. lia.
Qed.
End Climb.
Definition closed h n M T :=
  ClimbRun n M T /\ exists u, NF u /\ ZF n M T = (u ++ repCA (h-1)) ++ [pB;pDp;pB].
Lemma climb_entry p k jw M T Z :
  (1 <= k <= jw)%nat -> (2*k+jw <= p)%nat -> (M <= S p)%nat ->
  4 * N.of_nat (2*p+1)+7 <= p4 k -> T mod 4 = 0 -> (T / p4 jw) mod 4 <> 3 ->
  okW (lowW (4*T) (jw+1)) -> 8*p4 p <= 15*T -> T < p4 (S M) ->
  landF M (Z.of_N T) = Some Z -> closed k p M T.
Proof.
  intros [K J] P W Size Mod Dig Ok Low Hi Hit.
  destruct p as [|[|n]]; [lia|lia|].
  set (Y:=4*T-2*p4 (S (S n))).
  assert (A:ClimbAt (S (S n)) (S (S (S n))) T 1 (S n) (S M) Y).
  { unfold ClimbAt, Y. change (p4 1) with 4. split; [lia|]. split; [lia|].
    split; [rewrite (pow4_S (S M)); clear - Hi Low; lia|].
    exists 1,0. rewrite (pow4_S (S (S n))). clear - Low. lia. }
  assert (B:8*p4 (S n) <= 15*Y) by (unfold Y; rewrite (pow4_S (S n)) in Low |- *; clear - Low; lia).
  destruct (climb_from (S (S n)) (S (S (S n))) k jw 1 T K J P ltac:(lia) ltac:(clear - Size;lia) Mod Dig Ok
    1 (S n) (S M) Y A B ltac:(lia) ltac:(lia)) as [C F].
  split; [|exact F]. exact (climb_cons n M T Z Hit ltac:(clear - Low;lia) (absF_CL (S n) _ _ ltac:(lia) C)).
Qed.
Lemma climb0 p x : x < 2 * p4 (S p) -> ClimbAt p (S p) x 0 p (S p) (x + 2 * p4 (S p)) /\ 8 * p4 p <= 15 * (x + 2 * p4 (S p)).
Proof.
  intro H. unfold ClimbAt. rewrite !pow4_S in *. change (p4 0) with 1. split; [|lia].
  split; [lia|]. split; [lia|]. split; [lia|]. exists 0, 0. lia.
Qed.
Theorem cl_main1 p k0 jw x : (1 <= k0)%nat -> (k0 <= jw)%nat -> (2 * k0 + jw <= p)%nat ->
  4 * N.of_nat (2 * p + 1) + 7 <= p4 k0 -> x mod 4 = 0 -> (x / p4 jw) mod 4 <> 3 -> okW (lowW (4 * x) (jw + 1)) ->
  x < 2 * p4 (S p) ->
  let T1 := 4 * (x + 2 * p4 (S p)) - 2 * p4 p in
  2 * p4 p <= 4 * (x + 2 * p4 (S p)) /\ CL (p - 1) (S (S p)) T1 /\
  exists u, NF u /\ ZF (p - 1) (S (S p)) T1 = (u ++ repCA (k0 - 1)) ++ [pB; pDp; pB].
Proof.
  intros Hk0 Hkj Hp Hsz Hx4 Hdj Hwj Hxlt T1.
  destruct p as [|p']; [lia|].
  destruct (climb0 (S p') x Hxlt) as [HS0 L0]. destruct (climb_next _ _ _ _ _ _ _ HS0 L0) as (Hge & HS & L).
  split; [exact Hge|]. replace (S p' - 1)%nat with p' by (clear;lia).
  apply (climb_from (S p') (S (S p')) k0 jw 1 x Hk0 Hkj Hp ltac:(clear - Hp;lia) ltac:(clear - Hsz;lia) Hx4 Hdj) with (t := 1%nat);
  [| exact HS | exact L | clear;lia | clear - Hp;lia].
  change (p4 1) with 4. exact Hwj.
Qed.

(* The head is the leading base-four digit of a register with one
   extra place. Forgetting it commutes with each step of the climb.
   At the last step, the exit suffix B D' B recovers B D before it. *)
Lemma exit_BD x w u : NF w -> (2 <= length w)%nat ->
  exitW (x :: w) = u ++ [pB; pDp; pB] ->
  exists v, NF v /\ w ++ [pDp] = v ++ [pB; pD; pDp].
Proof.
  intros F L E. destruct (exists_last (l:=w) ltac:(intro H; rewrite H in L; cbn in L; lia)) as (v & y & ->).
  rewrite length_app in L. cbn [length] in L.
  destruct (exists_last (l:=v) ltac:(intro H; rewrite H in L; cbn in L; lia)) as (r & z & ->).
  apply NF_app in F as [F Y]. apply NF_app in F as [Fr _]. apply Forall_inv in Y.
  unfold exitW in E. rewrite !app_comm_cons, removelast_last, lastP_app in E.
  change (((x :: r) ++ [z]) ++ [pinc y] ++ [pB] = u ++ [pB] ++ [pDp] ++ [pB]) in E.
  rewrite !app_assoc in E. apply app_inj_tail in E as [E _].
  apply app_inj_tail in E as [E D]. apply app_inj_tail in E as [_ ->].
  exists r. split; [exact Fr|]. rewrite <- !app_assoc. destruct y; try discriminate; reflexivity.
Qed.
Lemma chain_of_climb q : forall M T u, (2 <= M)%nat -> T < 2 * p4 (S M) ->
  CL (S q) (S M) T -> ZF (S q) (S M) T = u ++ [pB; pDp; pB] ->
  okW (lowW T M) /\ ChOK (S M) (hOf M T) (lowW T M ++ [pDp]) (Gq q) (Hq q).
Proof.
  induction q as [|q IH]; intros M T u HM HT C Z.
  - cbn [CL] in C. destruct C as (_ & _ & W & _). rewrite lowW_S in W.
    split; [exact (proj1 W)|]. split; [reflexivity|].
    cbn [ZF] in Z. rewrite lowW_S in Z.
    eapply exit_BD; [apply NF_lowW|rewrite lowW_length; exact HM|exact Z].
  - cbn [CL] in C. destruct C as (H4 & _ & W & Hg & C). rewrite lowW_S in W.
    split; [exact (proj1 W)|].
    destruct (IH (S M) (4 * T - 2 * p4 (S (S q))) u ltac:(lia)
      ltac:(rewrite (pow4_S (S M)); lia) C Z) as [O K].
    exact (num_step M T q H4 HT Hg O K).
Qed.
Section ClimbG.
Variables (n k0 j : nat) (e1 : N) (M0 : nat).
Hypothesis Hk0 : (1 <= k0)%nat.
Hypothesis Hkj : (k0 <= j)%nat.
Hypothesis Hsz : 8 * N.of_nat n + 7 <= p4 k0.
Hypothesis He4 : e1 mod 4 = 0.
Hypothesis Hwj : okW (lowW e1 j).
Hypothesis Hcr : Tv (lowW e1 j) + 4 * N.of_nat (S M0) + 7 <= p4 (S j).
Theorem climbG q : (j + 2 * k0 <= q + 1)%nat -> (j <= M0)%nat -> (M0 + q + 2 <= 2 * n)%nat -> 2 * p4 (q + 2) < 15 * e1 -> e1 < 2 * p4 (S M0) ->
  okW (lowW e1 M0) /\ ChOK (S M0) (hOf M0 e1) (lowW e1 M0 ++ [pDp]) (Gq q) (Hq q).
Proof.
  intros Q J B Hlo Hhi.
  (* At n remaining steps, the offset is 2 times 4^(n+1).
     Adding it to the seed absorbs the initial offset modulo 4^(n+2). *)
  set (x := e1 + 2 * p4 (S (S q))).
  assert (X4 : x mod 4 = 0).
  { unfold x. rewrite pow4_S, N.Div0.add_mod, He4.
    replace (2 * (4 * p4 (S q))) with (2 * p4 (S q) * 4) by ring.
    rewrite N.Div0.mod_mul. reflexivity. }
  assert (A : ClimbAt (S q) (S M0) x 0 (S q) (S M0) e1).
  { split; [lia|]. split; [lia|]. split; [rewrite pow4_S; lia|].
    exists 1, 0. unfold x. change (p4 0) with 1. rewrite (pow4_S (S (S q))). lia. }
  assert (Low : lowW (p4 0 * x) (j+0) = lowW e1 j).
  { rewrite Nat.add_0_r, N.mul_1_l, lin3r20_jumpc.lowW_mod. unfold x.
    destruct (p4_div (S j) (S (S q)) ltac:(lia)) as [m E].
    rewrite E, N.mul_assoc, N.Div0.mod_add, <- lin3r20_jumpc.lowW_mod. reflexivity. }
  assert (R : seed_room (S M0) j 0 x).
  { unfold seed_room. rewrite Low, !Nat.add_0_r. exact Hcr. }
  replace (q + 2)%nat with (S (S q)) in Hlo by lia. rewrite pow4_S in Hlo.
  destruct (climb_using (S q) (S M0) k0 j 0 x Hk0 Hkj ltac:(lia) ltac:(lia) ltac:(lia)
    X4 ltac:(rewrite Low; exact Hwj) R 0 (S q) (S M0) e1 A ltac:(lia) ltac:(lia) ltac:(lia)) as (C & u & _ & Z).
  assert (2 <= k0)%nat by (destruct k0 as [|[|k]]; [lia|change (p4 1) with 4 in Hsz; lia|lia]).
  exact (chain_of_climb q M0 e1 _ ltac:(lia) Hhi C Z).
Qed.
End ClimbG.
Section Climb.
Variables (n k0 j : nat) (e1 : N).
Hypothesis Hk0 : (1 <= k0)%nat.
Hypothesis Hkj : (k0 <= j)%nat.
Hypothesis Hn : (2 * k0 + j + 2 <= n)%nat.
Hypothesis Hsz : 8 * N.of_nat n + 7 <= p4 k0.
Hypothesis He4 : e1 mod 4 = 0.
Hypothesis Hdj : (e1 / p4 j) mod 4 <> 3.
Hypothesis Hwj : okW (lowW e1 j).
Theorem climb_ok : p4 n <= e1 -> e1 < 2 * p4 (S n) ->
  okW (lowW e1 n) /\ ChOK (S n) (hOf n e1) (lowW e1 n ++ [pDp]) (Gq (n - 2)) (Hq (n - 2)).
Proof.
  intros Hlo Hhi. pose proof (p4_pos n).
  assert (R : Tv (lowW e1 j) + 4 * N.of_nat (S n) + 7 <= p4 (S j)).
  { apply top_space; [lia|exact Hdj|]. pose proof (p4_mono k0 j Hkj). lia. }
  apply (climbG n k0 j e1 n Hk0 Hkj Hsz He4 Hwj R); try lia.
  replace (n - 2 + 2)%nat with n by lia. lia.
Qed.
End Climb.
End lin3e22_climb.

Module lin3e22_aend.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3d28_dd lin3r19_jump lin3r20_round lin3r20_jumpc
 lin3s7_blk lin3r13_psi lin3e9_unit lin3e15_psi lin3e15_cross lin3e17_word lin3e17_abs lin3e17_val lin3e17_law lin3e17_ddj lin3e17_bval lin3e19_can
 lin3m2_ahalf lin3e22_climb.
Import lin3e19_head.
Fixpoint repCD (m : nat) : list ps := match m with O => [] | S m' => [pC; pD] ++ repCD m' end.
Lemma repCD_length m : length (repCD m) = (2 * m)%nat.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [repCD app length]. lia. Qed.
Lemma rpf_repCA m : rpf f0 0 (repCA m) = repCD m ++ [pC].
Proof.
  induction m as [|m IH]; [reflexivity|].
  cbn [repCA repCD app rpf plo phi_ mk]. rewrite IH. reflexivity.
Qed.
Definition lowE : list ps := [pC; pD; pC; pD; pC; pDp].
Lemma wE_shape hb u m : wEof hb (u ++ repCA (S m)) =
  (rpf f0 (hdd hb) u ++ [pD]) ++ (repCD m ++ lowE).
Proof.
  unfold wEof. rewrite rpf_app.
  cbn [repCA app rpf plo phi_]. rewrite rpf_repCA, (rpf_split f0 u), <- !app_assoc.
  cbn [app]. rewrite <- app_assoc. reflexivity.
Qed.
Lemma okGS_CD m : forall v l sl, okGS v = Some (l, sl) -> l <= 2 * sl + 1 ->
  exists l' sl', okGS (repCD m ++ v) = Some (l', sl') /\ l' <= 2 * sl' + 1.
Proof.
  induction m as [|m IH]; intros v l sl E H; [exists l, sl; split; assumption|].
  destruct (IH v l sl E H) as (l' & sl' & E' & H').
  cbn [repCD app okGS]. rewrite E'. cbn [okG1]. eexists _, _. split; [reflexivity|]. lia.
Qed.
Lemma p4_le a b : (a <= b)%nat -> p4 a <= p4 b.
Proof. intro H. apply N.pow_le_mono_r; lia. Qed.
Lemma LpN_ge k : p4 k <= LpN k.
Proof. pose proof (lin3e0_fastphi.LpN_q k) as E. rewrite pow4_S in E. pose proof (p4_pos k). lia. Qed.
Theorem okG_wE hb u m : NF u -> 2 * N.of_nat (length u + 2) + 1 <= LpN (2 * m + 6) ->
  okG (wEof hb (u ++ repCA (S m))).
Proof.
  intros Hu Hsz. rewrite wE_shape.
  assert (E0 : okGS lowE = Some (5461, 4000)) by reflexivity.
  destruct (okGS_CD m lowE _ _ E0 ltac:(lia)) as (l' & sl' & E' & H').
  destruct (okGS_ok _ _ _ E') as (_ & _ & El & _).
  assert (Ll : length (repCD m ++ lowE) = (2 * m + 6)%nat).
  { rewrite length_app, repCD_length. reflexivity. }
  rewrite Ll in El.
  apply (okGS_ext_okG _ _ l' sl'); [| exact E' |].
  - apply NF_app. split; [apply NF_f0|repeat constructor].
  - rewrite length_app, rpf_length. cbn [length]. lia.
Qed.
Lemma absQ_G p G : (1 <= p)%nat -> absQ G (dtsN p) = G + 4 + qK (p - 1).
Proof.
  intro Hp. destruct p as [|p]; [lia|]. cbn [dtsN absQ]. rewrite lin3e0_fastphi.LpF_eq, absQ_dts.
  replace (S p - 1)%nat with p by lia. reflexivity.
Qed.
Lemma absT_G p (T : Z) G : (1 <= p)%nat ->
  absT T G (dtsN p) = (4 ^ Z.of_nat p * (T - Z.of_N (G - 2) + 6 * Z.of_N (LpN p) - 6) - cK p)%Z.
Proof.
  intro Hp. rewrite <- (absT_dts p). destruct p as [|p]; [lia|]. cbn [dtsN absT]. f_equal.
  pose proof (LpN_pos (S p)). lia.
Qed.
Lemma p16 p : (16 ^ Z.of_nat p = 4 ^ Z.of_nat p * 4 ^ Z.of_nat p)%Z.
Proof. change 16%Z with (4 * 4)%Z. rewrite Z.pow_mul_l. reflexivity. Qed.
Lemma absT_closed p (T : Z) G : (1 <= p)%nat ->
  (15 * absT T G (dtsN p) = 15 * 4 ^ Z.of_nat p * (T - Z.of_N (G - 2)) - 8 * 16 ^ Z.of_nat p + 8)%Z.
Proof.
  intro Hp. rewrite (absT_G p T G Hp). pose proof (cK_closed p) as EK. pose proof (LpN_Z p) as EL.
  rewrite !Nat2Z.inj_succ, !Z.pow_succ_r in * by lia. rewrite (p16 p) in *.
  set (a := (4 ^ Z.of_nat p)%Z) in *. set (L := Z.of_N (LpN p)) in *. set (T0 := (T - Z.of_N (G - 2))%Z).
  clearbody a L T0. nia.
Qed.
Lemma cellsW_le3 w : cellsW w <= 3 * N.of_nat (length w).
Proof. induction w as [|x v IH]; [cbn; lia|]. cbn [cellsW length]. destruct x; cbn [ccl]; lia. Qed.
Lemma qK_ge p : 6 * p4 p <= qK p + 6.
Proof. destruct p as [|p]; [cbn; lia|]. cbn [qK]. pose proof (LpN_ge (S p)). lia. Qed.
(* The three climbs finish with the same register. Besides its value V,
   only the sum of the counter and the cells in its word is needed.
   Forming the ending adds seven to this sum. *)
Definition atRegisterE PE g V B l rr X :=
  exists w n, okG w /\ length w = PE /\ Ev w = V /\
    (Z.of_nat n + Z.of_N (cellsW w) = B + 7)%Z /\
    X -[tm]->+ cfgR l n (enc (fst (phiFN (FE PE tE) (idx w)))) (tc tE *> [S0]^^(N.to_nat (g - 4)) *> rr).
Lemma registerE_pre PE g V B l rr X Y : X -[tm]->* Y ->
  atRegisterE PE g V B l rr Y -> atRegisterE PE g V B l rr X.
Proof.
  intros Run (w & n & K & L & E & C & Last).
  exists w,n. exact (conj K (conj L (conj E (conj C (evstep_progress_trans _ _ _ _ Run Last))))).
Qed.
Definition EvEo (q M : nat) (h T0 : Z) : Z :=
  ((30720 * (h + 1) * 4 ^ Z.of_nat (M + q - 2) + 256 * 16 ^ Z.of_nat q - 480 * 4 ^ Z.of_nat q * T0 - 76) / 15)%Z.
Definition AOffOut (q M : nat) (hb : bool) (w : list ps) (G : N) (n : nat) (g : N) (l rr : side) : Prop :=
  exists u nE,
    NF u /\ length u = (M + q - 3)%nat /\ okG (wEof hb u) /\
    Ev (u ++ [pB; pDp; pB]) = absT (Ev w) G (dtsN q) /\
    nE + cellsW (wEof hb u) = N.of_nat n + cellsW w + absQ G (dtsN q) + 7 + N.of_nat (hdd hb) /\
    cfgR l n (reg hb w) (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN q)) (Dd *> [S0]^^(N.to_nat g) *> rr))
      -[tm]->+
    cfgR l (N.to_nat nE) (enc (fst (phiFN (FE (M + q + 3) tE) (idx (wEof hb u))))) (tc tE *> [S0]^^(N.to_nat (g - 4)) *> rr).
(* The concrete ending determines both quantities used by the
   register calculations. The suffix itself remains available above. *)
Lemma read_end q M hb w G n g l rr : (1<=q)%nat -> (3<=M+q)%nat -> AOffOut q M hb w G n g l rr ->
  atRegisterE (M + q + 3)%nat g (EvEo q M (Z.of_nat (hdd hb)) (Ev w - Z.of_N (G - 2)))
    (Z.of_nat n + Z.of_N (cellsW w) + Z.of_N (absQ G (dtsN q)) + Z.of_nat (hdd hb)) l rr
    (cfgR l n (reg hb w) (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN q)) (Dd *> [S0]^^(N.to_nat g) *> rr))).
Proof.
  intros Hq HM (u & nE & U & L & E & V & C & Run).
  exists (wEof hb u), (N.to_nat nE). split; [exact E|]. split; [rewrite wE_length;lia|]. split.
  - pose proof (Ev_wE hb u U) as F. rewrite V in F.
    replace (S (length u)) with (M+q-2)%nat in F by lia.
    pose proof (absT_closed q (Ev w) G Hq) as A.
    unfold EvEo. apply Z.div_unique_exact; [lia|]. clear - A F. nia.
  - split; [clear - C;lia|exact Run].
Qed.
Definition AEndOut p := AOffOut p (S p).

(* The final action only sees the total width L after the train.
   Three symbols are removed and the response ends at width L+3. *)
Lemma tail_run L k hb u0 : (2 <= k)%nat -> 4 * N.of_nat L + 7 <= p4 k -> NF u0 ->
  length ((u0 ++ repCA (k - 1)) ++ [pB; pDp; pB]) = L ->
  let u := u0 ++ repCA (k - 1) in
  NF u /\ (length u + 3 = L)%nat /\ okG (wEof hb u) /\
  forall n g l rr, 62 <= N.of_nat n -> 4100 <= g ->
  cfgR l n (reg hb (u ++ [pB; pDp; pB])) (tc t1 *> [S0]^^2 *> Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->+
  cfgR l (N.to_nat (N.of_nat n + 9)) (enc (fst (phiFN (FE (L + 3) tE) (idx (wEof hb u)))))
       (tc tE *> [S0]^^(N.to_nat (g - 4)) *> rr).
Proof.
  intros H Size N Len u. rewrite length_app in Len. cbn [length] in Len. fold u in Len.
  assert (F : NF u) by (apply NF_app; split; [exact N|apply NF_repCA]).
  assert (E : okG (wEof hb u)).
  { unfold u. replace (k - 1)%nat with (S (k - 2)) by lia. apply okG_wE; [exact N|].
    unfold u in Len. rewrite length_app, repCA_length in Len.
    pose proof (LpN_ge (2 * (k - 2) + 6)).
    pose proof (p4_le k (2 * (k - 2) + 6)%nat ltac:(lia)). lia. }
  split; [exact F|]. split; [exact Len|]. split; [exact E|].
  intros n g l rr B G. pose proof (e17_ddj_iter hb u g l (N.of_nat n) rr F E B G) as R.
  rewrite Nat2N.id in R. replace (length u + 6)%nat with (L + 3)%nat in R by lia. exact R.
Qed.

(* A lowered head can cost one more cell than an ordinary train.
   The width bound leaves enough for the final action in either case. *)
Lemma n1_big p k L w G b : (2 <= k < p)%nat -> 4 * N.of_nat L + 7 <= p4 k ->
  length w = L -> absQ G (dtsN p) <= N.of_nat b + cellsW w + 1 -> 62 <= N.of_nat b.
Proof.
  intros H B <- Q. rewrite absQ_G in Q by lia.
  pose proof (cellsW_le3 w). pose proof (qK_ge (p - 1)).
  assert (16 <= p4 k) by exact (p4_le 2 k (proj1 H)).
  pose proof (p4_le k (p - 1)%nat ltac:(lia)). lia.
Qed.
Lemma abs_end p M k hb w G n g l rr u0 :
  (2 <= k < p)%nat -> 4 * N.of_nat (M + p) + 7 <= p4 k -> NF u0 ->
  okG w -> length w = M -> (2 <= M)%nat -> 1 <= idx w -> 4100 <= g ->
  Abs M w G (dtsN p) ((u0 ++ repCA (k - 1)) ++ [pB; pDp; pB]) 2 ->
  AOffOut p M hb w G n g l rr.
Proof.
  intros H B F K L M2 I Hg A.
  destruct (abs_run _ _ _ _ _ _ A hb l n (Dd *> [S0]^^(N.to_nat g) *> rr) K L M2 I)
    as (_ & Len & _ & V & b & C & Run). rewrite dtsN_length in Len.
  pose proof (n1_big p k _ _ G b H B Len ltac:(clear - C; lia)) as Big.
  destruct (tail_run _ k hb _ (proj1 H) B F Len) as (U & Lu & E & Step).
  exists (u0 ++ repCA (k - 1)), (N.of_nat b + 9).
  split; [exact U|]. split; [lia|]. split; [exact E|]. split; [exact V|]. split.
  - pose proof (cells_wE hb _ U) as EC. clear - EC C. lia.
  - eapply evstep_progress_trans; [exact Run|]. exact (Step b g l rr Big Hg).
Qed.
(* The leading power may enter on either side of the first gap.
   Both choices satisfy the same climb relation at index zero. *)
Lemma window_end q M k jw x T hb w G n g l rr :
  (2 <= k <= jw)%nat -> (2 * k + jw <= q)%nat -> (jw <= M)%nat ->
  4 * N.of_nat (M + q) + 7 <= p4 k ->
  x mod 4 = 0 -> (x / p4 jw) mod 4 <> 3 -> okW (lowW x jw) ->
  ClimbAt q M x 0 q M T -> 8 * p4 q <= 15 * T ->
  okG w -> length w = M -> 1 <= idx w -> 6 <= G -> 4100 <= g ->
  (Ev w - Z.of_N (G - 2) = Z.of_N T)%Z -> AOffOut q M hb w G n g l rr.
Proof.
  intros [K J] Q Mj Size H4 D Win At L Hw Lw H1 HG Hg ET.
  destruct (climb_from q M k jw 0 x ltac:(lia) J Q Mj Size H4 D
    ltac:(cbn [N.of_nat]; rewrite N.pow_0_r, N.mul_1_l, Nat.add_0_r; exact Win)
    0 q M T At L (le_n _) ltac:(lia)) as [HC (u & Hu & E)].
  pose proof (abs_CL q M T w G ltac:(lia) ltac:(lia) HG ET HC) as HA. rewrite E in HA.
  exact (abs_end q M k hb w G n g l rr u ltac:(lia) Size Hu Hw Lw ltac:(lia) H1 Hg HA).
Qed.
Section AEnd.
Variables (p k0 jw : nat) (x : N).
Hypothesis Hk0 : (2 <= k0)%nat.
Hypothesis Hkj : (k0 <= jw)%nat.
Hypothesis Hp : (2 * k0 + jw <= p)%nat.
Hypothesis Hsz : 4 * N.of_nat (2 * p + 1) + 7 <= p4 k0.
Hypothesis Hx4 : x mod 4 = 0.
Hypothesis Hxlt : x < 2 * p4 (S p).
Hypothesis Hdj : (x / p4 jw) mod 4 <> 3.
Theorem e22_aend hb w G (n : nat) g l rr : okW (lowW x jw) ->
  okG w -> length w = S p -> 1 <= idx w -> 6 <= G -> 4100 <= g ->
  (Ev w - Z.of_N (G - 2) = Z.of_N (x + 2 * p4 (S p)))%Z -> AEndOut p hb w G n g l rr.
Proof.
  intros Hwj Hw Lw H1 HG Hg ET.
  destruct (climb0 p x Hxlt) as [At L].
  exact (window_end p (S p) k0 jw x _ hb w G n g l rr (conj Hk0 Hkj) Hp ltac:(lia)
    ltac:(clear - Hsz; lia) Hx4 Hdj Hwj At L Hw Lw H1 HG Hg ET).
Qed.
Theorem e22_aend0 hb w G (n : nat) g l rr w1 l0 sl0 : okW (lowW (4 * x) (jw + 1)) ->
  lowW x jw = w1 ++ [pB; pA] -> okGS (w1 ++ [pA; pDp]) = Some (l0, sl0) -> N.of_nat (S p) <= sl0 ->
  okG w -> length w = S p -> 1 <= idx w -> 6 <= G -> 4100 <= g ->
  (Ev w - Z.of_N (G - 2) = Z.of_N (x + 2 * p4 (S p)))%Z -> AEndOut p hb w G n g l rr.
Proof.
  intros Hwj EW EK Hsl Hw Lw H1 HG Hg ET.
  set (T0 := x + 2 * p4 (S p)) in *.
  destruct (lowW_hi (S p - jw) jw T0) as [U EU]. replace (S p - jw + jw)%nat with (S p) in EU by (clear - HG Hdj Hk0 Hp;lia).
  assert (EL : lowW T0 jw = lowW x jw).
  { rewrite lin3r20_jumpc.lowW_mod, (lin3r20_jumpc.lowW_mod x). f_equal. unfold T0.
    assert (E : 2 * p4 (S p) = 2 * p4 (S p - S jw) * p4 (S jw)).
    { rewrite <- N.mul_assoc, <- p4_add. f_equal. f_equal. f_equal. clear - HG Hdj Hk0 Hp;lia. }
    rewrite E. apply N.Div0.mod_add. }
  rewrite EL, EW in EU.
  assert (HNW : NF (U ++ w1 ++ [pB; pA])) by (rewrite <- EU; apply NF_lowW).
  assert (HU : NF U) by (apply NF_app in HNW; tauto).
  assert (Hw1 : NF w1) by (apply NF_app in HNW as [_ H]; apply NF_app in H; tauto).
  set (u1 := U ++ w1).
  assert (Hu1 : NF u1) by (apply NF_app; split; assumption).
  assert (LU : length (U ++ w1 ++ [pB; pA]) = S p) by (rewrite <- EU; apply lowW_length).
  assert (T4 : T0 mod 4 = 0).
  { unfold T0. rewrite (pow4_S p). replace (x + 2 * (4 * p4 p)) with (x + 2 * p4 p * 4) by (clear;lia).
    rewrite N.Div0.mod_add. exact Hx4. }
  assert (Tlt : T0 < p4 (S (S p))) by (unfold T0; rewrite (pow4_S (S p)); (clear - Hxlt;lia)).
  assert (ETv : Tv (U ++ w1 ++ [pB; pA]) = T0).
  { rewrite <- EU. pose proof (Tv_lowW T0 (S p)) as E. rewrite T4, (N.mod_small _ _ Tlt) in E. (clear - E HG Hdj T0; lia). }
  assert (HokX : okG (u1 ++ [pA; pDp])).
  { unfold u1. rewrite <- app_assoc. apply (okGS_ext_okG U _ l0 sl0 HU EK).
    rewrite !length_app in LU. cbn [length] in LU. (clear - HG Hdj Hsl LU T0; lia). }
  assert (LX : length (u1 ++ [pA; pDp]) = S p).
  { unfold u1. rewrite !length_app in *. cbn [length] in *. (clear - HG Hdj LU T0; lia). }
  assert (EvX : Ev (u1 ++ [pA; pDp]) = (Ev w - Z.of_N (G - 2))%Z).
  { rewrite ET, (Ev_app u1 _ Hu1), <- ETv. replace (U ++ w1 ++ [pB; pA]) with (u1 ++ [pB; pA])
      by (unfold u1; rewrite <- app_assoc; reflexivity).
    rewrite Tv_app, N2Z.inj_add, N2Z.inj_mul, N2Z.inj_pow, nat_N_Z. reflexivity. }
  destruct p as [|p']; [(clear - HG Hdj Hk0 Hkj Hp Hx4 T0 T4; lia)|].
  assert (HL5 : 5 <= LpN p') by (destruct p' as [|q]; [(clear - Hk0 Hp;lia)|]; rewrite LpN_S; pose proof (LpN_pos q); (clear - H;lia)).
  pose proof (LandAt (S (S p')) _ u1 _ _ Hu1 EndA HokX LX EvX) as Hit.
  destruct (Land_props (S (S p')) _ _ ltac:(lia) Hit) as (_ & _ & _ & EZ1).
  destruct (cl_main1 (S p') k0 jw x ltac:((clear - Hk0; lia)) Hkj Hp Hsz Hx4 Hdj Hwj Hxlt) as (Hge & HC & u0 & Hu0 & EZ).
  cbv zeta in HC, EZ. replace (S p' - 1)%nat with p' in HC, EZ by (clear - HG Hdj Hk0 Hkj Hp T0; lia). fold T0 in Hge, HC, EZ.
  pose proof (six_LpN p') as E6.
  assert (ET1 : (Ev (u1 ++ [pB; pB; pB]) - Z.of_N (6 * LpN p' - 4 - 2) = Z.of_N (4 * T0 - 2 * p4 (S p')))%Z).
  { rewrite EZ1, ET. (clear - E6 HL5 Hge T0; lia). }
  pose proof (abs_CL p' (S (S (S p'))) _ (u1 ++ [pB; pB; pB]) (6 * LpN p' - 4) ltac:((clear - Hk0 Hp T0; lia)) ltac:((clear; (clear; lia))) ltac:((clear - HL5 T0; lia)) ET1 HC)
    as HA. rewrite EZ in HA.
  assert (Run : Abs (S (S p')) w G (dtsN (S p')) ((u0 ++ repCA (k0 - 1)) ++ [pB; pDp; pB]) 2).
  { cbn [dtsN]. rewrite lin3e0_fastphi.LpF_eq.
    exact (AbsS _ _ _ (6 * LpN p') _ _ _ _ HG ltac:(clear - HL5; lia) Hit HA). }
  replace (2 * S p' + 1)%nat with (S (S p') + S p')%nat in Hsz by lia.
  exact (abs_end (S p') _ k0 hb _ _ n g l rr _ ltac:(lia) Hsz Hu0 Hw Lw ltac:(lia) H1 Hg Run).
Qed.
End AEnd.
Theorem psiE_life PE rho : rho < LpN PE ->
  Z.of_N (usedFN (FE PE tE) rho rho) = (Ev (blkN PE rho) + 2 * Z.of_nat PE + Z.of_N (gB PE 0))%Z.
Proof.
  intro Hr.
  assert (HF : famOK (FE PE tE)) by (left; reflexivity).
  rewrite (used_psi (FE PE tE) rho rho HF ltac:(cbn [maxSN]; lia) ltac:(lia)), N.sub_diag.
  unfold psi. rewrite <- !nat_N_Z, !(cells_fam (FE PE tE)) by (try exact HF; cbn [maxSN]; lia).
  cbn [levF rrF isOdd hdF baseF]. unfold gB.
  pose proof (idx3 (blkN PE rho) ltac:(pose proof (valW_blkN PE rho Hr); lia)) as I3.
  rewrite (idx_blkN PE rho Hr), blkN_length in I3. lia.
Qed.
Lemma registerE_ovf PE g V B l K rr X :
  atRegisterE PE g V B (ls l K) rr X ->
  let life := (V + 2 * Z.of_nat PE + Z.of_N (gB PE 0))%Z in
  (life + Z.of_nat (cOv PE) + 4 <= Z.of_N g)%Z ->
  exists rho n, (5 + 3 * Z.of_nat rho + Z.of_nat n = V + 2 * Z.of_nat PE + B + 12)%Z /\
    X -[tm]->+ lin3w_wipe.CHr l K (repeat Tp (S (3 + (3 * rho + n))))
         (WOv PE *> [S0]^^(Z.to_nat (Z.of_N g - 4 - life - Z.of_nat (cOv PE))) *> rr).
Proof.
  intros (w & n & Hw & L & <- & C & R) life Room.
  destruct (okG_blk _ Hw) as (_ & Hlt & Hb). rewrite L in Hlt, Hb.
  pose proof (idx3 _ (okG_fex _ Hw)) as I. rewrite L in I.
  pose proof (psiE_life _ _ Hlt) as U. rewrite Hb in U.
  exists (N.to_nat (idx w)), n. split; [lia|].
  eapply progress_trans; [exact R|].
  rewrite <- Z_N_nat. refine (ovf_N PE (idx w) l K n _ _ rr Hlt _). unfold life in *. lia.
Qed.
End lin3e22_aend.
