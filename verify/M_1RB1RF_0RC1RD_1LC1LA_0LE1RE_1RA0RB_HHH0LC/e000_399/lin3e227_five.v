From L3 Require lin3e137_cnt lin3e202_blank lin3e210_six lin3e221_next lin3e221_start lin3e224_class lin3e224_margin lin3e25_body lin3e35_kap lin3e36_res lin3e36_resK lin3e53_e3 lin3e53_q3 lin3e83_law.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e36_res lin3e36_resK lin3e210_six lin3e202_blank lin3e83_law lin3e137_cnt lin3e221_start lin3e221_next lin3e224_class lin3e25_body lin3e53_q3 lin3e224_margin.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma fit48 : fitsK 5 45.
Proof.
 unfold fitsK. change (i0K 5) with 4. unfold PbK.
 pose proof (PZ 5 ltac:(lia)). pose proof (lZ 5 ltac:(lia)). lia.
Qed.
Lemma room48 : 48<=count5.
Proof.
 unfold count5. destruct cntF_vals as (_ & F & _).
 rewrite (lin3e210_six.count 2 eq_refl). revert F. generalize (cntF 2). lia.
Qed.
Lemma early_margin i t : i<=80 -> t<=20 -> lin3e224_margin.margin 5 i t.
Proof.
 intros I T. unfold lin3e224_margin.margin,smallIndex,pK.
 pose proof (PZ 5 ltac:(lia)). pose proof (lZ 5 ltac:(lia)). lia.
Qed.
Lemma exp17 : largeExp 5 17 2.
Proof. unfold largeExp. lia. Qed.
Lemma finite_end : Fin beyond.
Proof. exact (Fin_fzV lin3e53_e3.e3_P). Qed.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque P0K lin3e213_pair.sizeM PK count5 lin3e218_return.depth lin3e222_child.above lin3e222_guard.childWidth cntA lin3e78_old.chk.
Local Opaque lin3e20_zone.denZ lin3e221_loop.PairInv.
