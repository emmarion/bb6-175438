From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e9_unit lin3e9_inv lin3e223_place lin3e38_k2.
Local Open Scope nat_scope.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_fin lin3e12_inv2 lin3e12_unit2 lin3e498_band lin3e498_cross lin3e503_high lin3e503_cert lin3e503_back.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem cert_full ka d h k c :
 (3<=ka)%nat -> highBand ka d -> d mod mZ h=c ->
 highWindow ka h k c -> exact_high ka d.
Proof.
 intros K (B & Band & _) C (Wo & Win).
 set (P:=upperP ka).
 pose proof (lvk2_K ka K) as H. fold (upperP ka) in H. fold P in H.
 destruct H as (S0' & L2 & _ & Lo & Range & Gap & D & _ & Hb & _ & _ & _ & _ & _ & HH).
 assert (V:lo2K ka<=d<=M2K ka).
 { split;[exact B|]. unfold M2K. apply Z.div_le_lower_bound;[lia|].
   clear - Band. unfold D02K,upperP in Band. lia. }
 assert (Pos:0<=d) by (clear - Lo B;lia).
 assert (Land:LandP2 P (Z.to_N d)).
 { apply Wok2_land with (h:=h) (c:=c);[exact Wo| |].
   - rewrite Z2N.id by exact Pos. exact C.
   - rewrite Z2N.id by exact Pos. exact (Range _ V). }
 split;[exact (proj1 (land_iff P _ ltac:(unfold P,upperP,Pnx;lia)) Land)|].
 exact (from_certificate P ltac:(unfold P,upperP,Pnx;lia) (KR P) (D02K ka) eq_refl D Hb
     k h c d Pos Land HH Band C Win).
Qed.
Theorem class_full ka d :
 (3<=ka)%nat -> highBand ka d -> d mod mZ (ka+5)=c2K ka -> exact_high ka d.
Proof.
 intros K B C. destruct (lvk2_K ka K) as (_ & _ & A & _ & _ & _ & _ & W & _).
 exact (cert_full ka d (ka+5) (ka+5) (c2K ka) K B C (conj A W)).
Qed.
Local Open Scope nat_scope.
