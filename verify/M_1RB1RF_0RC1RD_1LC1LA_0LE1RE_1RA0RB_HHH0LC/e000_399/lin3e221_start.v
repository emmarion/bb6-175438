From BusyCoq Require Helper TM.
From L3 Require lin3c3_marker lin3e115_e2 lin3e115_entry lin3e137_cnt lin3e201_apply lin3e203_parent lin3e203_ret lin3e210_pair lin3e210_six lin3e212_place lin3e213_pair lin3e218_pair lin3e221_blocks lin3e221_loop lin3e221_partial lin3e221_place lin3r_rules.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3c3_marker.
Import ListNotations.
From L3 Require Import lin3e203_ret lin3e213_pair lin3e210_pair lin3e115_entry lin3e212_place lin3e210_six lin3e203_parent lin3e201_apply lin3e218_pair lin3e115_e2 lin3e137_cnt lin3e221_blocks lin3e221_place lin3e221_partial lin3e221_loop.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition count5 := cntA 2 true.
Lemma enough_pairs : 16<=count5.
Proof.
 unfold count5. destruct cntF_vals as (_ & F & _).
 rewrite (lin3e210_six.count 2 eq_refl). revert F. generalize (cntF 2). lia.
Qed.
Theorem normalize_six n nn a v g h r l :
 ready_pair n nn a v g h ->
 let ka:=level n in
 let R:=end_train (countT ka) g (mk6 *> end_train (sizeV (t0 n)) h r) in
 exists c, atNext ka a v l R -[tm]->+ c /\
 pairState ka a 0 (Placed (tailgap ka a v)) l (rearTrains n g h r) c.
Proof.
 intros (F & J & G & B & _) ka R.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (place ka nn a v K F ltac:(lia) G B) as ((W & _) & P).
 exists (unitA ka a v l R). split;[exact (P _ _)|].
 split;[|exact (conj W eq_refl)].
 pose proof (tok1_ge ka nn K F a ltac:(lia)).
 unfold token_floor,i4K. split;[lia|intros j Y;lia].
Qed.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K sizeM lin3e209_supply.tsize lin3e35_kap.PK firstT count5 cntA lin3e78_old.chk.
