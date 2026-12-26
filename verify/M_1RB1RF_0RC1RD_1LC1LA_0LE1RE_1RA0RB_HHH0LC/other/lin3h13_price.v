From L3 Require lin3e306_descend lin3e306_gap.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From Coq Require Import Bool List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e223_place lin3e41_tow lin3e227_relay lin3e281_clear lin3e20_zone lin3e279_rows lin3h05_origin lin3e242_limit lin3e242_fall lin3e240_guard lin3e299_loose lin3e306_contact lin3e213_train lin3h09_frozen lin3e233_train lin3e233_mark lin3h09_down lin3h09_side lin3h11_token lin3e540_cross lin3e582_path lin3e560_gap lin3e571_last lin3e582_cap lin3h13_zone lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque tokT gapT cleared zoneT roomAtO.
Lemma band_exit z (tok:Z) (a:N) : a=Z.to_N tok -> (2<=a)%N ->
 (p4 (3+z)<=4*Z.of_N (a-2))%Z -> (tok<=4*p4 (3+z))%Z ->
 lin3e560_gap.strongPrice (S z) (Z.to_nat tok).
Proof.
 intros -> Low Lo Hi. unfold lin3e560_gap.strongPrice.
 change (3+z) with (S (S (S z))) in *. rewrite !fourS in *. pose proof (four_pos z). lia.
Qed.
Theorem exit_priced n Fb Q d ds row t c p b r :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let z:=z3 (child_size (d::ds)) p in
 let tok:=tokT (d::ds) (row::t) rr p in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p ->
 paidG p<=b -> (16*p4 (3+z)<=Z.of_nat b)%Z ->
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 lin3e582_path.shortPath d ds row t rr ->
 irrFar n Fb true (S (S p)) b r Q (zoneT (d::ds) (row::t) []) c ->
 lin3e560_gap.strongPrice (S z) (Z.to_nat tok) /\
 lin3e571_last.lastPrice (S z) (zoneT (d::ds) (cleared (d::ds) (row::t) rr (Z.to_N tok)) []).
Proof.
 intros ka rr z tok E Sc Paid High Young Room H Far.
 destruct (exit_stepT n Fb Q d ds row t c p b r E Sc Paid High Young Room H Far)
   as (dst & Low & _ & (Lo & _) & _).
 destruct (exit_capS n Fb Q d ds row t c p b r E Sc Paid High H Far) as (_ & Hi).
 assert (B:lin3e560_gap.strongPrice (S z) (Z.to_nat tok))
   by exact (band_exit z tok _ eq_refl Low Lo Hi).
 split;[exact B|]. apply lin3e582_cap.path_last;[exact H|exact B].
Qed.
Lemma band_frozen z e (y:Z) : e=S z -> (p4 e<=y)%Z -> (y<=11*p4 e)%Z ->
 lin3e560_gap.strongPrice z (Z.to_nat y).
Proof.
 intros -> Lo Hi. unfold lin3e560_gap.strongPrice. rewrite fourS in *. pose proof (four_pos z). lia.
Qed.
Theorem frozen_priced n Fb g tail Q ds ss C x v c p :
 let ka:=level n in let q:=PEof C in let e:=finalSize q p in
 let D:=lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v) in
 let B:=contact_mass C x (lin3e306_descend.left_gap C v) in
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 scales4 q p -> (32*p4 e<=Z.of_nat g)%Z ->
 lin3e540_cross.descend (upperP ka) ds ss (balanceAt ka (17+8*Q) (2+2*Q)) C x v ->
 irrFar n Fb false (S p) g tail Q (zoneT ds ss [loose C v]) c ->
 lin3e560_gap.strongPrice (S (p+q)) (Z.to_nat (credit4 q p D B)).
Proof.
 intros ka q e D B Young Room Sc Pay De Far.
 pose proof (frozen_capS n Fb false (S p) g tail Q ds ss C x v c p Sc De Far) as Hi.
 destruct Far as (F & R & Side & Free).
 destruct (frozen_round n Fb R Q ds ss C x v c p g tail Young Room Sc Pay F
    (descend_sound _ _ _ _ _ _ _ De) Side Free) as (y & b & T & dst & (Ye & Yv) & _).
 fold q D B in Ye. rewrite Ye in Yv.
 exact (band_frozen (S (p+q)) (finalSize q p) _ eq_refl Yv Hi).
Qed.
