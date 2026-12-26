From L3 Require lin3e16_res lin3e201_apply lin3e217_train lin3e218_return lin3k_phi.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e201_apply lin3e217_train lin3e218_return lin3e16_res.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition suffix8 n a v g h r :=
 frozen0 (depth n) (residue0 (depth n) (outputV n a v g) h) r.
Local Opaque lin3e137_cnt.cntA lin3e78_old.chk lin3e35_kap.P0K.
Lemma rest_pair L (f:nat->nat*list ps) i m :
 resN L (List.map f (seq i (S (S m)))) =
 resN (resN L (List.map f (seq (S (S i)) m))) [f i;f (S i)].
Proof. cbn [seq List.map]. destruct (f i),(f (S i)). reflexivity. Qed.
Lemma depth_formula n : depth n=21*t0 n+55.
Proof. exact (proj1 (proj2 (older_sizes n))). Qed.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
