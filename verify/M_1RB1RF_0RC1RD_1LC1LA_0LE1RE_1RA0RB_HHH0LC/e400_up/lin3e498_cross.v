From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e17_val.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3r19_jump.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e212_merge lin3e20_asc lin3e9_unit lin3e9_inv lin3e223_place.
Local Open Scope nat_scope.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_fin lin3e32_lv2 lin3e12_inv2 lin3e17_valb lin3e224_cross lin3e498_band lin3e28_merge.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition highWindow ka h k c :=
 Wok2 (upperP ka) h c=true /\
 mwin false (upperP ka) k h
 (Z.to_N ((D02K ka+4*c) mod 4^Z.of_nat (S (S h))))=true.
Theorem window_cross ka s n G h k c :
 (3<=ka)%nat -> (s<=2*LpN (S (upperP ka)))%N ->
 let d:=Z.of_N G-Z.of_N (bOf (S (upperP ka)) s) in
 highBand ka d -> d mod mZ h=c -> highWindow ka h k c ->
 let P:=upperP ka in let L:=bigSix ka in
 exists s1 n1 rho m,
 Crosses P s n G [L] [bigToken s n] s1 n1 (L-100) /\
 mergeB (S P) s1 n1 (L-100) (dtsN P)=Some (qHigh ka,rho,m) /\
 highPaid ka d rho m.
Proof.
 intros K T d (B & Band & _) C (Wo & Win) P L.
 pose proof (lvk2_K ka K) as H. fold (upperP ka) in H. fold P in H.
 destruct H as (S0' & L2 & _ & Lo & Range & Gap & D & _ & Hb & _ & _ & _ & _ & _ & HH).
 assert (V:lo2K ka<=d<=M2K ka).
 { split;[exact B|]. unfold M2K. apply Z.div_le_lower_bound;[lia|].
   clear - Band. unfold D02K,upperP in Band. lia. }
 assert (Cross:CrossZ2 P d [L]).
 { cbn [CrossZ2]. assert (Pos:0<=d) by (clear - Lo B;lia). split;[exact Pos|]. split.
   - apply Wok2_land with (h:=h) (c:=c);[exact Wo| |].
     + rewrite Z2N.id by exact Pos. exact C.
     + rewrite Z2N.id by exact Pos. exact (Range _ V).
   - exact (conj HH I). }
 destruct (merge2_core P S0' false k h c (KR P) (D02K ka)
   eq_refl D Win Hb [] s n G T Cross Band C) as (Bs & s1 & n1 & rho & m & X & M & O & Y & Z0).
 change (map Z.of_N (rev Bs)=[Z.of_N (bigToken s n)]) in Z0.
 assert (Eq:Bs=[bigToken s n]).
 { apply (f_equal (map Z.to_N)) in Z0. rewrite map_map in Z0.
   replace (map (fun x => Z.to_N (Z.of_N x)) (rev Bs)) with (rev Bs) in Z0.
   2:{ symmetry. rewrite <- (map_id (rev Bs)) at 2. apply map_ext. intro x. apply N2Z.id. }
   cbn [map] in Z0. rewrite N2Z.id in Z0. apply (f_equal (@rev N)) in Z0.
   rewrite rev_involutive in Z0. exact Z0. }
 subst Bs. exists s1,n1,rho,m. split;[exact X|]. split;[exact M|].
 destruct (mergeB_ok (S P) s1 n1 _ _ _ rho m 4100 0inf 0inf M ltac:(clear;lia)) as (_ & I & _).
 split;[exact I|]. split;[|exact O].
 unfold demand,lin3e212_merge.debit. fold P.
 assert (Q:PEof P=(2*S P+2)%nat) by (clear;unfold PEof;lia).
 rewrite Q. rewrite (used_psi (FE (2*S P+2) tE) rho rho (or_introl eq_refl)
   ltac:(change (rho<=LpN (2*S P+2)-1)%N;clear - I;lia) (N.le_refl _)).
 rewrite N.sub_diag,Y. reflexivity.
Qed.
