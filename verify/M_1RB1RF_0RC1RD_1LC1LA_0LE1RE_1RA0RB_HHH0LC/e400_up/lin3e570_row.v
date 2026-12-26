From L3 Require lin3e257_gate lin3e41_tow lin3e525_tick lin3e530_ledger lin3e551_read lin3e552_keep lin3e552_scan lin3e552_start lin3e558_quiet lin3e562_exit lin3e569_scan lin3e569_track.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e530_ledger lin3e41_tow lin3e525_tick lin3e257_gate.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e551_read.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lastPaid lin3e257_div.token lin3e505_pay.exitPay outR.
From L3 Require Import lin3e552_scan lin3e552_start lin3e552_keep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent outR.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope Z_scope.
Local Opaque lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque inputAt.
Local Open Scope Z_scope.
Local Transparent inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageValue.
From L3 Require Import lin3e558_quiet.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e555_age.ageBase.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageBase.
From L3 Require Import lin3e562_exit lin3e558_quiet.
Local Open Scope nat_scope.
Local Transparent lin3e555_age.ageBase.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e271_full.train_cost lin3e288_reserve.save.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4 lin3e39_inst.lamT lin3e39_inst.kapT.
From L3 Require Import lin3e552_scan lin3e552_keep lin3e552_start lin3e551_read lin3e569_scan lin3e569_track.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition rowIn d := inputAt (dlam d) (dkap d).
Definition rowList d r h := ledger (dlam d) (dkap d) r h (h/2).
Definition rowPrice d r h := passAt (dlam d) (dkap d) r h (h/2).
Definition rowFund d r h := fundedScan d (rowIn d r h) (rowList d r h).
Definition present d r h z :=
 onLedger (dP d) (dlam d) (dkap d) r h z /\ stocked (dP d) (dM d) z.
Local Transparent lastPaid.
Lemma price_position d r h : (2<=dlam d)%Z ->
 lastPaid (dP d) (rowIn d r h) (rowList d r h)=rowPrice d r h /\
 outR d (rowIn d r h) (length (rowList d r h))=rowPrice d r h.
Proof.
 intro L. split.
 - apply last_ledger;[exact L|pose proof (Nat.Div0.mul_div_le h 2);lia].
 - unfold rowList,ledger. rewrite map_length,seq_length. reflexivity.
Qed.
Lemma pay_book d r h z :
 (2<=dlam d)%Z -> present d r h z -> paidLedger d (rowIn d r h) z.
Proof.
 intros L [[R C] _]. split.
 - destruct R as (rs & G & a & b & t & -> & _). discriminate.
 - intros rs G a b t E. subst z.
   destruct (read_record _ _ _ _ _ _ _ _ _ _ R) as [Y _].
   unfold exactCount in C. rewrite visible_row in C.
   assert (B:length rs=h/2).
   { pose proof (Nat.div_mod h 2 ltac:(lia)). pose proof (Nat.mod_upper_bound h 2 ltac:(lia)).
     destruct a;cbn [spare] in C;lia. }
   rewrite B in Y. rewrite Y.
   destruct (price_position d r h L) as [A D]. exact (eq_trans A (eq_sym D)).
Qed.
Lemma hold_row d r h z w :
 (2<=dlam d)%Z -> present d r h z -> observed (dP d) (rowIn d r h) z w ->
 stocked (dP d) (dM d) w -> present d r (S h) w.
Proof.
 intros L [[R C] B] V W. split;[split|exact W].
 - exact (keep_record _ _ _ _ _ _ _ L R V).
 - refine (keep_count _ _ _ _ _ _ C V).
   destruct R as (rs & G & a & b & t & -> & _). discriminate.
Qed.
