From BusyCoq Require BB62 Helper.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3d25_train lin3d28_dd lin3m2_ahalf lin3e9_inv lin3e9_ret lin3e12_place lin3e12_ret lin3e17_val lin3e17_valb lin3e17_ret lin3e20_asc.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Definition lev : Type := (list N * option N * option N)%type.
Definition PEof (P : nat) : nat := (2 * P + 4)%nat.
Definition Pnx (P : nat) : nat := (4 * P + 8)%nat.
Fixpoint trailRuns (Gs : list N) (Rr : list run) : list run :=
  match Gs with [] => Rr | G :: Gs' => (S1, 6%N) :: (S0, G) :: trailRuns Gs' Rr end.
Definition runsA (P : nat) (oa : option N) (Rr : list run) : list run :=
  match oa with None => Rr | Some g => trRuns (dtr P) (endRuns g Rr) end.
Definition runsB (P : nat) (ob : option N) (Rr : list run) : list run :=
  match ob with None => Rr | Some gf => sRuns (WOv (PEof P)) ++ (S0, gf) :: Rr end.
Fixpoint runsZ (P : nat) (z : list lev) (Rt : list run) : list run :=
  match z with
  | [] => Rt
  | (Gs, oa, ob) :: z' => trailRuns Gs (runsA P oa (runsB P ob (runsZ (Pnx P) z' Rt)))
  end.
Definition denZ (P : nat) (z : list lev) (Rt : list run) : side := den (runsZ P z Rt) 0inf.
Lemma trailRuns_den Gs Rr : den (trailRuns Gs Rr) 0inf = trailR Gs (den Rr 0inf).
Proof. induction Gs as [|G Gs IH]; [reflexivity|]. cbn [trailRuns den trailR]. rewrite IH. reflexivity. Qed.
Lemma trailR_app oa : forall ob v, trailR (oa ++ ob) v = trailR oa (trailR ob v).
Proof. induction oa as [|G oa IH]; intros ob v; [reflexivity|]. cbn [app trailR]. rewrite IH. reflexivity. Qed.
Lemma denZ_cons P Gs oa ob z Rt :
  denZ P ((Gs, oa, ob) :: z) Rt = trailR Gs (den (runsA P oa (runsB P ob (runsZ (Pnx P) z Rt))) 0inf).
Proof. exact (trailRuns_den _ _). Qed.
Lemma gapsR_one X v : gapsR [X] v = [S0]^^(N.to_nat (X - 2)) *> [S1]^^6 *> v.
Proof. reflexivity. Qed.
Lemma trailR_one G v : trailR [G] v = [S1]^^6 *> [S0]^^(N.to_nat G) *> v.
Proof. reflexivity. Qed.
Lemma gapsR_cons X Bs v : gapsR (X :: Bs) v = gapsR Bs ([S0]^^(N.to_nat (X - 2)) *> [S1]^^6 *> v).
Proof. reflexivity. Qed.
Fixpoint newGs (Bs : list N) (Y : N) : N * list N :=
  match Bs with
  | [] => (Y, [])
  | X :: Bs' => let '(X1, gs) := newGs Bs' X in (X1, gs ++ [(Y - 2)%N])
  end.
Lemma gapsR_new Bs : forall Y v,
  gapsR Bs ([S0]^^(N.to_nat (Y - 2)) *> v) = [S0]^^(N.to_nat (fst (newGs Bs Y) - 2)) *> trailR (snd (newGs Bs Y)) v.
Proof.
  induction Bs as [|X Bs IH]; intros Y v; [reflexivity|].
  cbn [gapsR newGs]. specialize (IH X ([S1]^^6 *> [S0]^^(N.to_nat (Y - 2)) *> v)).
  destruct (newGs Bs X) as [X1 gs]. cbn [fst snd] in *. rewrite IH, trailR_app. reflexivity.
Qed.
Section Asc.
Variable XF : nat -> N -> N -> N -> list N -> option (list N * N * N * N).
Hypothesis XF_ok : forall P s n G Gs Bs s' n' Ge,
  XF P s n G Gs = Some (Bs, s', n', Ge) -> Crosses P s n G Gs Bs s' n' Ge.
Variables fs fu fc : nat.
Lemma denA_some P g Rr : 1 <= P ->
  den (runsA P (Some g) Rr) 0inf = trainR (map N.to_nat (dtsN P)) (Dd *> [S0]^^(N.to_nat g) *> den Rr 0inf).
Proof. intro HP. unfold runsA. rewrite trRuns_den, endRuns_den. apply (dts_train P _ HP). Qed.
Lemma mergeB_PE P s n G PE rhoE nE : mergeB (S P) s n G (dtsN P) = Some (PE, rhoE, nE) -> PE = PEof P /\ 1 <= P.
Proof.
  intro EM. destruct (mergeB_ok (S P) s n G (dtsN P) PE rhoE nE 4100 0inf 0inf EM ltac:(lia)) as (E & _).
  rewrite dtsN_length in E. split; [unfold PEof; lia|].
  unfold mergeB in EM. cbv zeta in EM.
  destruct (2 <=? S P)%nat eqn:E2; [apply Nat.leb_le in E2; lia|]. cbn [andb] in EM. discriminate.
Qed.
End Asc.
