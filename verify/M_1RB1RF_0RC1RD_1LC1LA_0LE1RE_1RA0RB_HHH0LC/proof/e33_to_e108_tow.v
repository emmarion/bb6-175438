(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d25_to_e24_law_p1 e108_to_xv8_fall e12_to_e12_place e27_to_e38_up e40_to_e273_merge e9_to_e16_pi
 landing r2_to_r6_sym.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e108_l1.
Import lin3k_phi lin3e20_zone lin3b2_rle lin3e24_law.
Local Open Scope Z_scope.
Lemma frB_low K jj : map (fun b => (b - 2)%N) (rev (frB K jj)) = map (fun i => (6 * lin3b1_jump.LpN (K + i))%N) (rev (seq 1 jj)).
Proof. unfold frB. rewrite <- map_rev, map_map. apply map_ext. intro i. rewrite lin3b1_jump.LpN_eq. lia. Qed.
Definition leanGs (K jj : nat) (t : N) : list N :=
  map (fun i => (6 * lin3b1_jump.LpN (K + i))%N) (rev (seq 1 jj)) ++ [(t - 2)%N; (6 * lin3b1_jump.LpN K)%N].
Definition leanRuns (K jj : nat) (t g : N) (R1 : list run) : list run :=
  trailRuns (leanGs K jj t) (runsA K (Some g) R1).
Lemma last_cons108 {A} (X : A) Bs Y : last (X :: Bs) Y = last Bs X.
Proof. revert X Y. induction Bs as [|B Bs IH]; intros X Y; [reflexivity|]. change (last (X :: B :: Bs) Y) with (last (B :: Bs) Y). rewrite (IH B Y), (IH B X). reflexivity. Qed.
Lemma newGs_gen : forall Bs Y, newGs Bs Y = (last Bs Y, tl (map (fun b => (b - 2)%N) (rev (Y :: Bs)))).
Proof.
  induction Bs as [|X Bs IH]; intro Y; [reflexivity|].
  cbn [newGs]. rewrite IH, last_cons108. f_equal.
  change (rev (Y :: X :: Bs)) with (rev (X :: Bs) ++ [Y]). rewrite map_app. cbn [map].
  destruct (map (fun b => (b - 2)%N) (rev (X :: Bs))) as [|z zs] eqn:E; [|reflexivity].
  apply (f_equal (@length N)) in E. rewrite length_map, length_rev in E. discriminate.
Qed.
Lemma newGs_lean K jj t :
  newGs (t :: frB K (S jj)) (N.of_nat (6 * Lp K + 2)) = (N.of_nat (6 * Lp (K + S jj) + 2), leanGs K jj t).
Proof.
  rewrite newGs_gen, (frB_S K jj). unfold leanGs. rewrite <- frB_low, lin3b1_jump.LpN_eq. f_equal; [apply (last_last (t :: _))|].
  change (N.of_nat (6 * Lp K + 2) :: t :: ?l) with ([N.of_nat (6 * Lp K + 2); t] ++ l). rewrite !rev_app_distr. cbn [rev app map tl]. rewrite !map_app. cbn [map app].
  repeat (f_equal; try lia).
Qed.
Lemma skipn_nth108 {A} (l : list A) (d : A) : forall n, (n < length l)%nat -> skipn n l = nth n l d :: skipn (S n) l.
Proof.
  induction l as [|x l IH]; intros n Hn; [cbn in Hn; lia|].
  destruct n as [|n]; [reflexivity|]. cbn [length] in Hn. cbn [skipn nth]. apply IH. lia.
Qed.
End lin3e108_l1.

Module lin3e103_asc.
Import lin3b1_jump lin3b2_rle lin3e9_unit lin3e20_zone lin3e30_carry.
Local Close Scope Z_scope.
Definition AscWR (P : nat) (s n G : N) (z : list lev) (Rt : list run) (X1 : N) (z' : list lev) (Rt' : list run) : Prop :=
  forall l0, WalkResult l0 P s n G z Rt X1 z' Rt'.
Definition AscW (P : nat) (X r : Z) (G : N) (z : list lev) (Rt : list run) (X1 : N) (z' : list lev) (Rt' : list run) : Prop :=
  forall s n, (s <= 2 * LpN (S P))%N -> Z.of_N (6 + 3 * s + n) = X -> Z.of_N G = (r + Z.of_N (bOf (S P) s))%Z ->
  AscWR P s n G z Rt X1 z' Rt'.
Lemma ascR_WR P s n G z X1 z' : AscR P s n G z X1 z' -> forall Rt, AscWR P s n G z Rt X1 z' Rt.
Proof. intros H Rt l0. exact (H Rt l0). Qed.
Theorem ascV_W P X r z X1 z' : AscV P X r z X1 z' -> forall G Rt, AscW P X r G z Rt X1 z' Rt.
Proof. intros H G Rt s n Hs EX EG. apply ascR_WR. exact (H s n G Hs EX EG). Qed.
End lin3e103_asc.

Module lin3e108_tow.
Import lin3k_phi lin3b1_jump lin3e9_unit lin3e9_inv lin3e12_place lin3e8_arith lin3e20_asc lin3e20_zone lin3e30_lv2 lin3b2_rle
 lin3e24_end lin3e24_law lin3e108_end lin3e108_l1 lin3e40_cross lin3e103_asc.
Local Open Scope Z_scope.
Lemma tl_app108 {A} (a b : list A) : a <> [] -> tl (a ++ b) = tl a ++ b.
Proof. destruct a; [contradiction|reflexivity]. Qed.
Lemma last_app108 {A} (a b : list A) d : b <> [] -> last (a ++ b) d = last b d.
Proof.
  intro Hb. induction a as [|x a IH]; [reflexivity|]. cbn [app]. destruct (a ++ b) as [|y l] eqn:E.
  - destruct a; [cbn in E; contradiction|discriminate].
  - exact IH.
Qed.
Theorem lean_endG K j Bs s n G H g t Rt : (2 <= K)%nat ->
  (s <= 2 * LpN (S (K + S j)))%N -> (bOf (S (K + S j)) s <= G)%N ->
  let d := UKg (K + S j) - Z.of_N (G - bOf (S (K + S j)) s) in
  Lands K (UKg K - d) -> (32 * N.of_nat K + 30 <= H)%N ->
  Z.of_N g = Z.of_N H - 4 * d - 12 -> Z.of_N t = 3 * d + 14 ->
  End24 Bs (K + S j) s n G (trailR [H] (den Rt 0inf))
        (t :: frB K (S j) ++ (6 + 3 * s + n)%N :: Bs) (N.of_nat (6 * Lp K + 2)) (runsA K (Some g) Rt).
Proof.
  intros HK Hs Hb d HL HH Hg Ht. destruct (cross_land K H d HK HL ltac:(lia)) as (s' & n' & Ge & Cr & Hs' & GH & _ & Lab & Price).
  assert (EPl : Places K s' Ge g) by (split; [exact Hs'|]; clear - Price Hg GH; unfold UKg in *; lia).
  replace t with (6 + 3 * s' + n')%N by (clear - Lab Ht; lia).
  refine (climb K H Ge s' n' (den Rt 0inf) _ _ d ltac:(lia) ltac:(destruct HL; lia) Cr (fun Bs' => E_place Bs' K s' n' _ g Rt ltac:(lia) EPl) (S j) Bs s n G Hs Hb _).
  unfold d; ring.
Qed.
Theorem ascW_lean P K jj X r G Gs1 H Gs2 oa ob z Rt :
  (2 <= K)%nat -> P = (K + S jj)%nat -> CrossG P r Gs1 ->
  let re := rAt (KR P) r (map gz Gs1) in
  let d := UKg P - re in
  0 <= re -> Lands K (UKg K - d) -> 0 <= Z.of_N H - 4 * d - 12 ->
  AscW P X r G ((Gs1 ++ H :: Gs2, oa, ob) :: z) Rt (Z.to_N X)
       [(map (fun x => Z.to_N (KU P + 4 - 3 * x)) (removelast (trR (KR P) r (map gz Gs1))) ++ [(6 * lin3b1_jump.LpN P)%N], None, None)]
       (leanRuns K jj (Z.to_N (3 * d + 14)) (Z.to_N (Z.of_N H - 4 * d - 12))
          (trailRuns Gs2 (runsA P oa (runsB P ob (runsZ (Pnx P) z Rt))))).
Proof.
  intros HK EP HCZ re d Hre HL Hg s n Hs EX EG l0.
  assert (HH : (32 * N.of_nat K + 30 <= H)%N) by (pose proof HL as (_ & _ & Rm & _); pose proof (AP_UKg K ltac:(lia)); pose proof (six_wide K HK); clear - Rm H0 H1 Hg HK; lia).
  assert (Ht : 0 <= 3 * d + 14) by (destruct (cross_land K H d HK HL ltac:(lia)) as (_ & _ & _ & _ & _ & _ & D0 & _); lia).
  assert (Er : (Z.of_N G - Z.of_N (bOf (S P) s))%Z = r) by (clear - EG; lia).
  rewrite <- Er in HCZ.
  destruct (crossU_run P ltac:(lia) Gs1 s n G Hs HCZ) as (Bs & s1 & n1 & Ge & HX & _ & ERe & EBl).
  pose proof HX as (HB & Hs1 & RunX).
  rewrite Er in ERe, EBl. fold re in ERe.
  set (Rt2 := trailRuns Gs2 (runsA P oa (runsB P ob (runsZ (Pnx P) z Rt)))).
  set (g := Z.to_N (Z.of_N H - 4 * d - 12)). set (t := Z.to_N (3 * d + 14)).
  assert (Hb : (bOf (S P) s1 <= Ge)%N) by (clear - ERe Hre; lia).
  assert (Ed : UKg P - Z.of_N (Ge - bOf (S P) s1) = d) by (unfold d; clear - ERe Hre; lia).
  pose proof (lean_endG K jj Bs s1 n1 Ge H g t Rt2 HK) as HE.
  rewrite <- EP in HE. cbv zeta in HE. rewrite Ed in HE.
  specialize (HE Hs1 Hb HL HH ltac:(unfold g; rewrite Z2N.id by exact Hg; reflexivity) ltac:(unfold t; rewrite Z2N.id by exact Ht; reflexivity)).
  destruct (end24_run l0 _ _ _ _ _ _ _ _ _ HE HB) as (Run & HB' & Ha).
  exists (t :: frB K (S jj) ++ (6 + 3 * s1 + n1)%N :: Bs), (N.of_nat (6 * Lp K + 2)), (runsA K (Some g) Rt2).
  split; [|split; [exact HB'|split; [exact Ha|]]].
  - eapply evstep_progress_trans; [|exact Run].
    unfold Arr, denZ. cbn [runsZ btoks flat_map]. fold Rt2.
    rewrite trailRuns_den, trailR_app. cbn [trailR]. rewrite <- trailRuns_den. fold Rt2.
    exact (RunX l0 _).
  - rewrite gapsR_new, newGs_gen. cbn [fst snd].
    unfold denZ. cbn [runsZ runsB]. rewrite trailRuns_den. change (runsA P None ?T) with T.
    assert (EL : last (t :: frB K (S jj) ++ (6 + 3 * s1 + n1)%N :: Bs) (N.of_nat (6 * Lp K + 2)) = Z.to_N X /\
                 tl (map (fun b => (b - 2)%N) (rev (N.of_nat (6 * Lp K + 2) :: t :: frB K (S jj) ++ (6 + 3 * s1 + n1)%N :: Bs))) =
                 (map (fun x => Z.to_N (KU P + 4 - 3 * x)) (removelast (trR (KR P) r (map gz Gs1))) ++ [(6 * lin3b1_jump.LpN P)%N]) ++ leanGs K jj t).
    { rewrite EX in EBl.
      destruct (newGs_vals Bs (6 + 3 * s1 + n1)%N _ _ EBl) as [F1 F2]. rewrite newGs_gen in F1, F2. cbn [fst snd] in F1, F2.
      split.
      - change (t :: frB K (S jj) ++ (6 + 3 * s1 + n1)%N :: Bs) with ((t :: frB K (S jj)) ++ (6 + 3 * s1 + n1)%N :: Bs).
        rewrite last_app108 by discriminate. rewrite last_cons108, <- F1, N2Z.id. reflexivity.
      - change (N.of_nat (6 * Lp K + 2) :: t :: frB K (S jj) ++ (6 + 3 * s1 + n1)%N :: Bs)
          with ([N.of_nat (6 * Lp K + 2); t] ++ frB K (S jj) ++ (6 + 3 * s1 + n1)%N :: Bs).
        rewrite !rev_app_distr. rewrite map_app, map_app.
        assert (Hne : map (fun b : N => (b - 2)%N) (rev ((6 + 3 * s1 + n1)%N :: Bs)) <> []).
        { intro E. apply (f_equal (@length N)) in E. rewrite length_map, length_rev in E. discriminate E. }
        rewrite tl_app108.
        2:{ intro E. apply app_eq_nil in E. exact (Hne (proj1 E)). }
        rewrite tl_app108 by exact Hne. rewrite F2.
        rewrite map_map. unfold leanGs. rewrite <- frB_low, (lin3b1_jump.LpN_eq K), frB_S, rev_app_distr. cbn [rev app map].
        rewrite <- !app_assoc. cbn [app]. f_equal; [apply map_ext; intro x; f_equal; lia|].
        f_equal; [rewrite <- EP, LpN_eq; lia|]. f_equal. f_equal. f_equal. lia. }
    destruct EL as [E1 E2]. rewrite E1, E2. unfold leanRuns. rewrite trailR_app, trailRuns_den. reflexivity.
Qed.
End lin3e108_tow.
