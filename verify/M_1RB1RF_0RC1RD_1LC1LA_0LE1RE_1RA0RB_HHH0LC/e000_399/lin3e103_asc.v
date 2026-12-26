From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3s3_ret lin3e9_unit lin3e9_inv lin3e9_ret lin3e12_ret lin3e20_asc lin3e20_zone lin3e30_carry.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Close Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition FinS (l : side) : Prop := exists L : list run, l = den L 0inf.
Lemma FinS_ls l Bs : FinS l -> FinS (ls l (btoks Bs)).
Proof.
  intros [L ->]. exists (lin3s3_ret.stackN (btoksN Bs) ++ L). rewrite lin3s3_ret.stackN_den, btoks_N. reflexivity.
Qed.
Lemma Walk_ls l0 A B a Rr : Walk (ls l0 (btoks B)) A a Rr = Walk l0 (A ++ B) a Rr.
Proof. unfold Walk. rewrite btoks_app, ls_app3. reflexivity. Qed.
Definition AscWR (P : nat) (s n G : N) (z : list lev) (Rt : list run) (X1 : N) (z' : list lev) (Rt' : list run) : Prop :=
  forall l0, FinS l0 -> exists BsN a Rr,
    Arr l0 [] P s n G (denZ P z Rt) -[tm]->+ Walk l0 BsN a Rr /\ ge2 BsN /\ (2 <= a)%N /\
    gapsR BsN ([S0]^^(N.to_nat (a - 2)) *> den Rr 0inf) = [S0]^^(N.to_nat (X1 - 2)) *> denZ P z' Rt'.
Definition AscW (P : nat) (X r : Z) (G : N) (z : list lev) (Rt : list run) (X1 : N) (z' : list lev) (Rt' : list run) : Prop :=
  forall s n, (s <= 2 * LpN (S P))%N -> Z.of_N (6 + 3 * s + n) = X -> Z.of_N G = (r + Z.of_N (bOf (S P) s))%Z ->
  AscWR P s n G z Rt X1 z' Rt'.
Lemma ascR_WR P s n G z X1 z' : AscR P s n G z X1 z' -> forall Rt, AscWR P s n G z Rt X1 z' Rt.
Proof.
  intros H Rt l0 _.
  destruct (H Rt []) as (Gs & Rr1 & Bs & s1 & n1 & Ge & BsN & a & Rr & EZ & HX & HE & EG).
  rewrite !app_nil_r in HE.
  destruct (e20_climber_walk l0 P s n G Gs Bs s1 n1 Ge (den Rr1 0inf) BsN a Rr HX HE) as (Run & HB & Ha).
  exists BsN, a, Rr. split; [|split; [exact HB|split; [exact Ha|exact EG]]].
  unfold Arr, denZ. rewrite EZ, trailRuns_den. exact Run.
Qed.
Theorem ascV_W P X r z X1 z' : AscV P X r z X1 z' -> forall G Rt, AscW P X r G z Rt X1 z' Rt.
Proof. intros H G Rt s n Hs EX EG. apply ascR_WR. exact (H s n G Hs EX EG). Qed.
