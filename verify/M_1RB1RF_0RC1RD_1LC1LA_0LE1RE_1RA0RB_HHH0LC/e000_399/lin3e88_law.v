From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_norm lin3e88_dec lin3e88_pure.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem norm_run v T Hd W l n r : hok Hd = true -> inOK v T W -> W <> [] -> (12 * Z.of_nat (length W) <= Ew W)%Z ->
  let k := tnorm (3 * length W) W in let Z := itw k W in
  cfgR l n (rin v Hd W) (tc (tin v T W) *> [S0]^^(ckW W Z) *> r) -[tm]->* cfgR l (3 * k + n) (rin v Hd Z) (tc (tin v T Z) *> r) /\
  okG Z /\ (1 <= idx Z)%N /\ length Z = length W /\ (Ew Z = Ew W - Z.of_nat (ckW W Z))%Z /\ ckW W Z <= 4 * k /\ k <= 3 * length W /\
  (forall i, i < k -> ~ okG (itw i W)).
Proof.
  intros HH HI Hne HE k Z.
  destruct (mpost_R v T Hd W (3 * length W) 0 0 HH HI Hne HE (le_n _)) as (A & _ & C). fold k in A, C. fold Z in A, C.
  split; [|exact C].
  destruct (mpost_ok _ _ _ _ _ _ _ _ _ _ A) as (R & _). specialize (R l n r).
  replace (k + 0 - 0) with k in R by lia. replace (ckW W Z + 0 - 0) with (ckW W Z) in R by lia.
  destruct R as [[E1 E2]|[_ R]]; [|exact (progress_evstep _ _ _ R)].
  rewrite E2. replace (3 * k + n) with n by lia. apply evstep_refl.
Qed.
