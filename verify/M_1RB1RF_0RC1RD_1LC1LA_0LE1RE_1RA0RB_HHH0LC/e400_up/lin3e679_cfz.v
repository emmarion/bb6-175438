From L3 Require lin3e12_inv2 lin3e12_unit2 lin3e15_cross lin3e15_inst lin3e15_ucls lin3e257_measured lin3e316_wide lin3e38_win lin3e41_tow lin3e669_origin lin3e9_inv lin3e9_unit lin3r20_jumpc lin3s7_blk.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3s7_blk lin3e9_unit lin3e9_inv lin3e15_ucls lin3e15_cross lin3e41_tow lin3e316_wide.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e108_end.UKg AP lin3b1_jump.LpN.
From L3 Require Import lin3r20_jumpc lin3e12_unit2 lin3e12_inv2 lin3e15_inst lin3e38_win lin3e257_measured lin3e669_origin.
Local Open Scope nat_scope.
Lemma same_nf u w :
 NF u -> okS w=okGS w -> okS (u++w)=okGS (u++w).
Proof.
 intros H E. induction H as [|x v F H IH];[exact E|].
 cbn [app okS okGS]. rewrite IH.
 destruct (okGS (v++w)) as [[l s]|];destruct x;try reflexivity;discriminate.
Qed.
Theorem wok2_generic P h c :
 Wok2 P h c=true -> WokG (AP P) ucfz P h c=true.
Proof.
 unfold Wok2,WokG. cbv zeta.
 change (uD ucfz) with 4%Z. change (Z.of_N (ub ucfz)) with 3%Z.
 set (om:=lowW (Z.to_N ((AP P+4-(c-c mod 4)) mod mZ h)) h).
 intro H. apply andb_prop in H as [H T].
 destruct (tail3 om) as [u|] eqn:E;[|discriminate].
 pose proof (tail3_ok _ _ E) as Y.
 assert (L:length om=h) by (unfold om;apply lowW_length).
 assert (F:NF u).
 { assert (A:NF om) by (unfold om;apply NF_lowW).
   rewrite Y in A. apply NF_app in A. exact (proj1 A). }
 assert (A:(h-length (uvi ucfz))=length u).
 { rewrite Y in L. unfold wNF in L. rewrite length_app in L.
   change (length (uvi ucfz)) with 3. cbn [length] in L. lia. }
 rewrite Y,A. unfold wNF. rewrite firstn_app,skipn_app,Nat.sub_diag,firstn_all,skipn_all.
 cbn [firstn skipn app]. rewrite app_nil_r.
 rewrite <- (same_nf u (uvi ucfz) F eq_refl), <- (same_nf u (uvo ucfz) F eq_refl).
 change (u++uvi ucfz) with (wIn u). change (u++uvo ucfz) with (wOut u).
 rewrite T. apply andb_prop in H as [H Z0]. apply andb_prop in H as [H C].
 apply andb_prop in H as [_ J]. rewrite J,C,Z0. reflexivity.
Qed.
Theorem bottom_wide k :
 7<=k -> wide (lowD k 3).
Proof.
 intro K. split;[exact (proj1 (proj2 (proj1 (bottom_ready k K))))|].
 split.
 - change (Z.of_N (9*N.of_nat (dP (lowD k 3))+111)=Z.of_N (9*N.of_nat (dP (lowD k 3))+108+3)). lia.
 - split;[change (0<=4<=1000)%Z;lia|]. exact (wok2_generic _ _ _ (wok2_K k ltac:(lia))).
Qed.
