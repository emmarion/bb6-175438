(* 3 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require TM.
From L3 Require Import e110_to_h08_path e17_to_f74_low e184_to_e227_upper e185_to_e650_third e224_to_e483_uniform e227_to_e335_child
 e227_to_e610_mature e252_to_e391_range e491_to_e706_join e499_to_e512_hit e547_to_h17_limit e558_to_h89_step e570_to_e617_path e577_to_h36_gate
 e610_to_h07_all e83_to_e89_tokj.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e639_edge.
Import List lin3e83_law lin3e547_bounds lin3e550_early lin3e549_bounds lin3e550_first lin3e546_cut lin3e639_limit.
Local Opaque pK firstPrice lin3e617_path.clockAt lin3e637_depth.horizon.
Lemma need_Z D b m : length D=3 ->
 (Z.of_nat (need D b m)+131=256*(4^Z.of_nat b*(Z.of_nat m+3)))%Z.
Proof.
 intro H. pose proof (f_equal Z.of_nat (need_exact D b m H)) as X.
 rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul,Nat2Z.inj_pow,Nat2Z.inj_add in X. exact X.
Qed.
Lemma scale_bound b : (Z.of_nat b+1<=4^Z.of_nat b)%Z.
Proof. induction b;[exact (Z.le_refl 1)|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. Qed.
Theorem final_horizon D b m x :
 length D=3 -> firstPrice (b+8) x -> (need D b m<=x <-> m<=10).
Proof.
 intros L X.
 pose proof (need_Z D b m L) as B. pose proof (scale_bound b) as P.
 assert (E:(4^Z.of_nat (b+8)=4^Z.of_nat b*65536)%Z).
 { rewrite Nat2Z.inj_add,Z.pow_add_r by lia. reflexivity. }
 split.
 - intro H. destruct (le_dec m 10);[assumption|].
   assert (U:(3584*4^Z.of_nat b<=Z.of_nat (need D b m)+131)%Z) by nia.
   exfalso. exact (Nat.lt_irrefl x (Nat.lt_le_trans _ _ _ (refuse_age (b+8) x (need D b m) ltac:(lia) X ltac:(lia)) H)).
 - intro H. assert (U:(Z.of_nat (need D b m)+131<=3328*4^Z.of_nat b)%Z) by nia.
   exact (admt_age (b+8) x (need D b m) ltac:(lia) X ltac:(lia)).
Qed.
Theorem seven_limit x : firstPrice 7 x -> 839<=x<=842.
Proof.
 intro X. split.
 - apply (proj1 (X 838)). apply safe_second;[lia|].
   pose proof (scale_level 7 ltac:(lia)) as T.
   change (3*pK 7=23*16384-11)%Z in T. lia.
 - pose proof (proj2 (proj2 (second_before_root 7 x ltac:(lia) X))) as T.
   assert (B:beyond x<846).
   { apply Nat.nle_gt. intro H.
     pose proof (lin3e546_cut.prior_limit 7 (callDate 846) (callDate (beyond x)) ltac:(lia) ltac:(unfold callDate;lia) T) as U.
     refine (late_date 7 (callDate 846) ltac:(lia) ltac:(unfold callDate;lia) _ U).
     pose proof (scale_level 7 ltac:(lia)) as E.
     change (3*pK 7=23*16384-11)%Z in E. change (pK 7<=125561+2*7+162)%Z. lia. }
   unfold beyond in B. pose proof (Nat.div_mod (x-200) 180 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (x-200) 180 ltac:(lia)). lia.
Qed.
End lin3e639_edge.

Module lin3h07_free.
Import lin3e224_margin lin3e223_cycle lin3e227_relay lin3e228_loop lin3e368_origin lin3e369_depth lin3r_rules lin3e221_loop lin3e223_place
 lin3e577_tick lin3e578_move lin3e582_flow lin3e583_pass lin3h05_origin lin3e614_free lin3e221_next lin3h07_young lin3h07_all.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma earlier_roomO o n Q J : Q<=J -> roomAtO o n J -> roomAtO o n Q.
Proof. unfold roomAtO,margin,smallIndex,pairsO,indexO,countO. destruct o;cbn [origin];lia. Qed.
Theorem mature_upO o n Fb R Q z z' c :
 let ka:=level n in first_dateO o ka<=Q -> roomAtO o n Q ->
 freeAtO o n Fb R Q z c ->
 goesUp (upperP ka) (balanceAt ka (indexO o Q) (countO o Q)) z z' ->
 exists dst, c -[tm]->+ dst /\ freeAtO o n Fb R (S Q) z' dst.
Proof.
 intros ka D0 [J M] H T.
 rewrite (free_mature o n Fb R Q z c D0) in H.
 assert (W:window ka (indexO o Q) (countO o Q) 2)
   by exact (conj (current_rangeO o ka Q D0) (conj (le_n _) M)).
 pose proof (window_checks ka _ _ _ ltac:(unfold ka,level;lia) W 2 (le_n _)) as [A _].
 pose proof (window_both _ _ _ _ _ _ (proj1 H) (proj1 (proj2 (proj2 H))) W) as F.
 assert (U:upperStep ka (indexO o Q) (countO o Q) z z').
 { intros x y _. pose proof (T (Z.of_N (bigToken x y))) as L.
   rewrite N2Z.id in L. exact L. }
 assert (G2:gates ka (indexO o (S (S Q))) (countO o (S (S Q)))).
 { replace (indexO o (S (S Q))) with (indexO o Q+8*2) by (unfold indexO;lia).
   replace (countO o (S (S Q))) with (countO o Q+2*2) by (unfold countO;lia). exact A. }
 destruct (mature_step o n Fb Q _ z z' R c J F (le_n _) G2 U H) as (dst & Run & Mt).
 exists dst. split;[exact Run|].
 rewrite free_mature by (fold ka;lia). exact Mt.
Qed.
Theorem free_upO o n Fb R Q z z' c :
 let ka:=level n in (Q<first_dateO o ka -> origin o<=Q) -> roomAtO o n Q ->
 freeAtO o n Fb R Q z c ->
 goesUp (upperP ka) (balanceAt ka (indexO o Q) (countO o Q)) z z' ->
 exists dst, c -[tm]->+ dst /\ freeAtO o n Fb R (S Q) z' dst.
Proof.
 intros ka E Rm H T.
 destruct (lt_dec Q (first_dateO o ka)) as [D|D].
 2:{ exact (mature_upO o n Fb R Q z z' c ltac:(fold ka;lia) Rm H T). }
 specialize (E D). destruct o.
 - cbn [origin] in E. rewrite free_true in H. rewrite index_true,count_true in T.
   destruct (early_upT n Fb R Q z z' c E D H T) as (dst & Run & F).
   exists dst. rewrite free_true. exact (conj Run F).
 - rewrite free_regular in H. rewrite index_regular,count_regular in T.
   destruct (lin3e578_move.early_up n Fb R Q z z' c D H T) as (dst & Run & F).
   exists dst. rewrite free_regular. exact (conj Run F).
Qed.
Local Opaque freeAtO upperP goesUp roomAtO.
Theorem free_actionsF o n Fb R f Q h a p z b w c :
 (forall J, f J=balanceAt (level n) (indexO o J) (countO o J)) ->
 origin o<=Q -> roomAtO o n (Q+h-1) ->
 routeActions (upperP (level n)) f Q h a p z b p w ->
 freeAtO o n Fb R Q z c ->
 exists dst, c -[tm]->* dst /\ freeAtO o n Fb R (Q+h) w dst.
Proof.
 intro Hf. revert Q a z c. induction h as [|h IH];intros Q a z c Og L T H.
 - destruct T as (_ & _ & ->). exists c. rewrite Nat.add_0_r. split;[constructor|exact H].
 - destruct T as (d & i & t & V & B).
   assert (E:i=p) by (pose proof (actions_order _ _ _ _ _ _ _ _ _ _ B);
      pose proof (route_order _ _ _ _ _ _ _ _ V);lia). subst i.
   assert (Less:Q<=Q+S h-1) by (clear;lia).
   pose proof (earlier_roomO o n Q _ Less L) as Room.
   pose proof (flat_action _ _ _ _ _ _ _ _ V eq_refl) as Step.
   rewrite Hf in Step.
   destruct (free_upO o n Fb R Q z t c (fun _=>Og) Room H Step) as (s & P & F).
   replace (Q+S h) with (S Q+h) in * by lia.
   destruct (IH (S Q) _ _ _ (Nat.le_trans _ _ _ Og (Nat.le_succ_diag_r Q)) L B F) as (dst & U & A).
   exists dst. exact (conj (progress_evstep _ _ _ (progress_evstep_trans _ _ _ _ P U)) A).
Qed.
Lemma dateO_point o ka J : atDateO o ka J=balanceAt ka (indexO o J) (countO o J).
Proof. unfold atDateO. reflexivity. Qed.
Theorem free_actionsO o n Fb R Q h a p z b w c :
 origin o<=Q -> roomAtO o n (Q+h-1) ->
 routeActions (upperP (level n)) (atDateO o (level n)) Q h a p z b p w ->
 freeAtO o n Fb R Q z c ->
 exists dst, c -[tm]->* dst /\ freeAtO o n Fb R (Q+h) w dst.
Proof. exact (free_actionsF o n Fb R _ Q h a p z b w c (dateO_point o (level n))). Qed.
End lin3h07_free.

Module lin3h12_origin.
Import lin3b1_jump lin3e221_loop lin3e223_place lin3e227_relay lin3e20_zone lin3h08_path lin3e526_path lin3h07_shift lin3h07_all lin3h05_origin
 lin3e224_rear lin3e230_enter lin3e9_unit.
Lemma open_upO o n Fb R Q z c :
 let ka:=level n in let i:=indexO o Q in let t:=countO o Q in
 freeAtO o n Fb R Q z c ->
 exists u x Y, carryData ka (i+8) (S (S t)) u x /\
 (u<=2*LpN (S (upperP ka)))%N /\
 (Z.of_N Y-Z.of_N (bOf (S (upperP ka)) u)=balanceAt ka i t)%Z /\
 c=upAt (upperP ka) (freeLeftO o n Fb Q) u x Y (denZ (upperP ka) z R).
Proof.
 destruct o;intros ka i t.
 - rewrite free_true,left_true. unfold i,t. rewrite index_true,count_true.
   exact (open_upT n Fb R Q z c).
 - rewrite free_regular,left_regular. unfold i,t. rewrite index_regular,count_regular.
   exact (free_up n Fb R Q z c).
Qed.
Local Opaque lin3e577_tick.goesUp roomAtO lin3e93_sweep.p4.
End lin3h12_origin.
