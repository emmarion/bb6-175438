(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From L3 Require Import e17_to_f74_low e184_to_e227_upper e210_to_e221_start e213_to_e220_choice e213_to_e221_partial e222_to_e364_carry
 e227_to_e335_child e22_to_e55_even e36_to_e78_old e52_to_e53_q3 e74_to_e196_spill e83_to_e89_tokj e89_to_e701_range.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e227_five.
Import lin3e35_kap lin3e36_res lin3e36_resK lin3e210_six lin3e202_blank lin3e83_law lin3e137_cnt lin3e221_start lin3e221_next lin3e224_class
 lin3e25_body lin3e53_q3 lin3e224_margin.
Local Open Scope Z_scope. Local Open Scope nat_scope.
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
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque P0K lin3e213_pair.sizeM PK count5 lin3e218_return.depth lin3e222_child.above lin3e222_guard.childWidth cntA lin3e78_old.chk
 lin3e20_zone.denZ lin3e221_loop.PairInv.
End lin3e227_five.

Module lin3e235_five.
Import lin3e210_six lin3e137_cnt lin3e221_start lin3e224_class lin3e228_loop lin3e227_five String.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK count5 lin3e218_return.depth lin3e222_child.above lin3e222_guard.childWidth cntA
 lin3e78_old.chk lin3e227_upper.UpInv lin3e227_upper.zone lin3e20_zone.denZ lin3e227_relay.Relay lin3e221_loop.PairInv lin3e228_free.advance
 lin3e228_free.Aligned lin3e224_guard.upperOK balanced lin3e92_inv.remT.
Lemma window56 : window 5 41 8 2.
Proof. split;[unfold largeExp;lia|]. split;[lia|apply early_margin;lia]. Qed.
Local Transparent count5 cntA.
Lemma room64 : 64<=count5.
Proof.
 unfold count5. destruct cntF_vals as (_ & F & _).
 rewrite (lin3e210_six.count 2 eq_refl). revert F. generalize (cntF 2). lia.
Qed.
Local Opaque count5 cntA.
End lin3e235_five.
