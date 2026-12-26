From BusyCoq Require Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop lin3e279_rows lin3e422_light lin3e526_path lin3e529_join lin3e540_touch lin3e582_path lin3e626_close lin3i14_e626_close lin3e91_chain lin3e628_ratio lin3i14_e628_close.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3c3_marker.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e626_kind lin3i14_e626_kind lin3e525_bridge lin3e623_stop lin3e582_step lin3e41_tow lin3e233_train lin3e366_train lin3b2_rle lin3e525_relay lin3e394_rows lin3e359_return lin3e203_ret lin3e401_scale lin3e605_split lin3e233_mark lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque child_size atDate freeAt newRows stableSize.
Definition shortInput s p q e b R :=
 match s with
 | Swept one =>
   scales3 q (e-2) /\ 64<=p-2 /\ far_scale (sizeD q (e-2)) (farSize one p) /\
   (power e<=Z.of_nat b<=p4 (z3 q (e-2)))%Z /\
   mk6 *> trainE e b (suffix s p)=den R 0inf
 | _ => stableSize s p q /\ suffix s p=den R 0inf
 end.
Lemma odd_entry n Q s p e b d ds row ss R c :
 let k:=level n in let r:=atDate k Q in let q:=child_size (d::ds) in
 let z:=newRows (d::ds) (row::ss) r e in
 roomAt n Q -> dP d=upperP k -> shortPath d ds row ss r ->
 light_rows (d::ds) (row::ss) r -> shortInput s p q e b R ->
 freeAt n (Fb1R (S n)) R Q (zoneT (d::ds) (row::ss) []) c ->
 farReturn n Q s p (contactScale s q e) (contactDigit s b (d::ds) (row::ss) r) z c.
Proof.
 intros k r q z Room E T L H F. unfold r in T. pose proof T as S0. rewrite relay_date in S0.
 destruct (path_stop n _ R Q d ds row ss c E S0 F) as (mid & Run & u & x & C & A).
 rewrite <-relay_date in A.
 assert (J:exists a,c -[tm]->+ a /\
   wide_farHit s p e b (d::ds) (row::ss) r u x (freeLeft n (Fb1R (S n)) Q) a).
 { destruct s.
   - destruct H as (Scale & Min & Far & [G U] & Eq).
     destruct (rows_cross _ _ _ _ _ _ _ _ _ _ _ Scale G Eq A) as (y & P & Y).
     exists y. exact (conj (progress_evstep_trans _ _ _ _ Run P)
       (conj Scale (conj Min (conj Far (conj U Y))))).
   - exists mid. exact (conj Run (conj (proj1 H) (ex_intro _ R (conj (proj2 H) A)))).
   - exists mid. exact (conj Run (conj (proj1 H) (ex_intro _ R (conj (proj2 H) A)))).
   - exists mid. exact (conj Run (conj (proj1 H) (ex_intro _ R (conj (proj2 H) A)))). }
 destruct J as (y & Path & Hit).
 destruct (wide_far_closed n Q s p e b d ds row ss u x y Room T L C Hit)
   as (Rt & v & dst & Tail & B & Move & Free).
 exists Rt,v,dst. exact (conj Tail (conj B (conj (progress_trans _ _ _ _ Path Move) Free))).
Qed.
