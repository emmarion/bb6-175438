From L3 Require lin3e0_fastphi.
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
From L3 Require Import lin3e20_zone lin3e212_merge lin3e27_merge lin3e20_asc lin3e9_unit lin3e223_place lin3e38_k2.
Local Open Scope nat_scope.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_fin lin3e224_guard lin3e32_lv2 lin3e12_inv2 lin3e17_valb.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition bigSix ka := (6*lin3e0_fastphi.LpF (upperP ka))%N.
Definition qHigh ka := (2*S (upperP ka)+2)%nat.
Definition highPaid ka d rho m :=
 let P:=upperP ka in
 (rho<LpN (qHigh ka))%N /\
 Z.of_N (demand P rho)=lin3e212_merge.debit P d /\
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*d+OGc (S P) (KR P) true.
Theorem upper_cross ka s n G :
 (3<=ka)%nat -> (s<=2*LpN (S (upperP ka)))%N ->
 let d:=Z.of_N G-Z.of_N (bOf (S (upperP ka)) s) in
 upperOK ka d ->
 let P:=upperP ka in let L:=bigSix ka in
 exists s1 n1 rho m,
 Crosses P s n G [L] [bigToken s n] s1 n1 (L-100) /\
 mergeB (S P) s1 n1 (L-100) (dtsN P)=Some (qHigh ka,rho,m) /\
 highPaid ka d rho m.
Proof.
 intros K T d (C & B & Band & _) P L.
 pose proof (lvk2_K ka K) as H. fold (upperP ka) in H. fold P in H.
 destruct H as (S0' & L2 & Wo & Lo & Range & Gap & D & Win & Hb & _ & _ & _ & _ & _ & HH).
 assert (V:lo2K ka<=d<=M2K ka).
 { split;[exact B|]. unfold M2K. apply Z.div_le_lower_bound;[lia|].
   clear - Band. unfold D02K,upperP in Band. lia. }
 assert (Cross:CrossZ2 P d [L]).
 { cbn [CrossZ2]. assert (Pos:0<=d) by (clear - Lo B;lia). split;[exact Pos|]. split.
   - apply Wok2_land with (h:=(ka+5)%nat) (c:=c2K ka);[exact Wo| |].
     + rewrite Z2N.id by exact Pos. exact C.
     + rewrite Z2N.id by exact Pos. exact (Range _ V).
   - exact (conj HH I). }
 destruct (merge2_core P S0' false (ka+5) (ka+5) (c2K ka) (KR P) (D02K ka)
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
