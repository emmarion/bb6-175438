From L3 Require lin3b1_jump lin3e190_merge lin3e213_train lin3e216_room lin3e221_loop lin3e230_cost lin3e230_tight lin3e236_deposit lin3e238_cross lin3e239_band lin3e240_size lin3e241_size lin3e243_affine lin3e243_place lin3e243_range lin3e244_cap lin3e244_five lin3e244_loop lin3e244_move lin3e245_fire lin3e245_last lin3e271_full lin3e348_residue lin3e34_tr lin3e350_issue lin3e351_fee lin3e38_lvl lin3e38_up lin3e39_inst lin3e42_fast lin3e93_sweep lin3t_round.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e236_deposit.
Import ListNotations.
From L3 Require Import lin3e241_size lin3e42_fast lin3e221_loop lin3e216_room lin3e38_lvl lin3e244_cap lin3e245_fire lin3e38_up lin3e213_train lin3e190_merge lin3e239_band lin3e230_cost lin3e245_last lin3e243_range lin3e244_five lin3e240_size lin3e351_fee lin3e350_issue lin3e348_residue lin3e271_full lin3e230_tight lin3e244_loop lin3e244_move lin3e238_cross lin3e39_inst lin3e243_place lin3e243_affine lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.PEc topSix newLv lin3e9_inv.gz.
Lemma both_mass n r h y g gf rho m s inc :
 let ka:=level n in let st:=both3 ka r y in let P:=front3 ka in
 let x:=frontLast ka (shift3 ka 4 r) st in
 6<=h -> series3 ka r h -> row_res ka -> (p4 (odd4 n)<=Z.of_nat y)%Z ->
 st=(rsOf st,topSix ka,Some g,Some gf) ->
 measured4 ka x g rho m s inc -> (Z.of_nat y<=2*thirdGap P gf)%Z ->
 (Z.of_nat (mass (FO (fourthSize ka) t1) s (N.to_nat (inc+m))
    (N.to_nat (Z.to_N (thirdGap P gf)))) mod 4=(Z.of_nat y-1) mod 4)%Z.
Proof.
 intros ka st P x D F Res Y E M L.
 set (a:=shift3 ka 1 r).
 set (t:=post3 ka a y).
 set (u:=advance3 ka (shift3 ka 2 r) t).
 set (b:=frontLast ka (shift3 ka 2 r) t).
 set (c:=frontLast ka (shift3 ka 3 r) u).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (F 1 ltac:(lia)) as A. fold a in A.
 pose proof (proj2 (initial_front n a y 0%N Y A)) as S0a.
 destruct (seed3 ka r h y ltac:(lia) F S0a) as (W & Len & Al).
 destruct (two_shapes ka r 2 _ W) as (H & J & Len' & _ & V).
 destruct (next_zone ka r h 2 _ K F ltac:(lia) ltac:(rewrite Len;lia) Al H) as (T & _).
 destruct (next_zone ka r h 3 _ K F ltac:(lia) ltac:(rewrite Len',Len;lia) T J) as (U & _).
 pose proof (proj1 (front_last _ _ _ K Al (series_cap ka r h 2 _ F ltac:(rewrite Len;lia)))) as B.
 pose proof (proj1 (front_last _ _ _ K T (series_cap ka r h 3 _ F ltac:(rewrite Len',Len;lia)))) as C.
 pose proof (proj1 (front_last _ _ _ K U (series_cap ka r h 4 _ F ltac:(rewrite V,Len;lia)))) as X.
 change (bounded3 ka b) in B. change (bounded3 ka c) in C. change (bounded3 ka x) in X.
 assert (E1:Some (train_cost P b c)=Some g) by exact (f_equal (fun z:lst=>snd (fst z)) E).
 assert (E2:Some (frozen P y a b)=Some gf) by exact (f_equal snd E).
 injection E1 as E1. injection E2 as E2.
 pose proof (third_one ka b c x K Res B C X) as O. fold P in O. rewrite E1 in O.
 pose proof (mass_one _ _ _ _ _ _ _ (Z.to_N (thirdGap P gf)) M O) as R.
 assert (Q:P+P+7<=odd4 n).
 { pose proof (proj1 (fourth_scale n)). unfold P,ka,odd4,even4. lia. }
 assert (N:(Z.of_nat P mod 4=0)%Z) by
   (change (Z.of_nat (PL ka 2) mod 4=0)%Z;destruct (PL_mod4 ka 1);lia).
 pose proof (save_mod P (N.of_nat (y-2)) a b (regA_PL ka 2 K) N
   (fresh_rich _ _ _ Q Y) (proj1 (allows_range _ _ A)) (proj1 (proj2 B)) (proj2 (proj2 B))) as S.
 change (thirdGap P (frozen P y a b) mod 4=Z.of_N (N.of_nat (y-2)) mod 4)%Z in S.
 rewrite E2 in S. pose proof (four_pos (odd4 n)) as Pos.
 assert (Min:(2<=Z.of_nat y)%Z) by (pose proof (compare_p4 1 (odd4 n) ltac:(lia)) as Lo; change (p4 1) with 4%Z in Lo;lia).
 clear - R S Min L. lia.
Qed.
