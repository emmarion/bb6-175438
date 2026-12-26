From L3 Require lin3e271_full lin3e288_reserve lin3e34_tr lin3e41_tow lin3e525_tick lin3e526_scan lin3e530_ledger lin3e551_read lin3e557_fields lin3e562_fields lin3e565_pass lin3e569_track lin3e570_quiet lin3e570_row.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e530_ledger lin3e41_tow lin3e271_full lin3e288_reserve lin3e525_tick.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e526_scan lin3e551_read.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR.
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
From L3 Require Import lin3e34_tr.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageValue.
From L3 Require Import lin3e557_fields.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e555_age.ageBase.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageBase.
From L3 Require Import lin3e562_fields.
Local Open Scope nat_scope.
Local Transparent lin3e555_age.ageBase.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill.
From L3 Require Import lin3e565_pass.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e562_history.lastAt train_cost save.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4 lin3e39_inst.lamT lin3e39_inst.kapT.
From L3 Require Import lin3e551_read lin3e569_track lin3e557_fields lin3e562_fields lin3e565_pass lin3e570_row lin3e570_quiet.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque train_cost save lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Definition feeAt d r h := train_cost (dP d) (rowPrice d r (S h)) (rowPrice d r (S (S h))).
Definition savedAt d r h G := save (dP d) G (rowPrice d r h) (rowPrice d r (S h)).
Definition sentAt d r h G :=
 further (dP d) (rowPrice d r (h+3)) (feeAt d r h) (savedAt d r h G).
Definition keptAt d r h := returnGap (dP d) (rowPrice d r (h+3)) (feeAt d r h).
Lemma row_slots d r h G :
 h mod 4=1 ->
 slot3 d r h G=((h+3)/2,sixGap (dP d),Some (feeAt d r h),Some (savedAt d r h G)).
Proof.
 intro H. destruct (slot_offsets h H) as (A & B & C).
 unfold slot3. rewrite three_slots. replace (h+3) with (S (S (S h))) by lia.
 unfold feeAt,savedAt,rowPrice. rewrite <-A,<-B,<-C. reflexivity.
Qed.
Lemma row_view d r h z G a b :
 present d r h z -> visible z=(h/2,G,a,b) ->
 z=lvOf (dP d) (rowList d r h,G,a,b)::tl z.
Proof.
 intros A E. destruct (ledger_shape _ _ _ _ _ _ (proj1 A)) as (g & i & j & t & -> & H).
 rewrite visible_row in E. injection E as _ -> -> ->. reflexivity.
Qed.
Lemma row_slots_paid d r h : rowFund d r h ->
 scanned d (rowIn d r h) (rowList d r h).
Proof.
 intros [B M]. split;[exact B|]. split;[exact M|].
 destruct (price_position d r h (proj1 (proj2 (proj1 B)))) as [F J]. exact (eq_trans F (eq_sym J)).
Qed.
Lemma row_clock d r h z G :
 present d r h z -> (exists m,visible z=(m,G,None,None)) ->
 visible z=(h/2,G,None,None).
Proof.
 intros A (m & E). destruct (ledger_shape _ _ _ _ _ _ (proj1 A)) as (g & a & b & t & -> & B).
 rewrite visible_row in E |- *. unfold ledger in *. rewrite map_length,seq_length in E |- *.
 injection E as <- -> -> ->. reflexivity.
Qed.
