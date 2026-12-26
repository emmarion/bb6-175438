From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_full lin3e20_zone lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e213_pair lin3e220_choice lin3e330_generate lin3e51_sweepv lin3e111_item lin3e123_tg lin3e123_chk lin3e9_inv lin3e77_real lin3e330_five lin3e332_link lin3e123_data.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fgap ka h f w := N.of_nat (residueM ka (h+2) (2+S f) w).
Definition fsize ka := 2*PK ka+3.
Lemma frozen_obj ka h f w R :
 den (start_runs ka h f w R) 0inf =
 itemsV [XO (OB (fsize ka) (fgap ka h f w))] (den R 0inf).
Proof.
 rewrite <-start_den. unfold frozenM,fgap. cbn [itemsV objsV]. rewrite Nat2N.id.
 replace (sizeM ka) with (S (fsize ka)) by (unfold sizeM,PEof,fsize;lia).
 apply WOv_fzB. unfold fsize. lia.
Qed.
Definition older_classes := skipn 2 left_to_match.
Definition frozen_ok w :=
 inItB (XO (OB (fsize 5) (fgap 5 h5 f5 w))) (toIt (B 31395 3 125588 125589)).
Lemma two_items a b its r :
 trailR [a] (itemsV [b] (itemsV its r))=itemsV (XM a::b::its) r.
Proof. destruct b;reflexivity. Qed.
Local Opaque start_gap fgap fsize left_to_match older_classes.
