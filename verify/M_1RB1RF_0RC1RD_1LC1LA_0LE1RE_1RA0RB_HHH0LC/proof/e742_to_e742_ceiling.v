(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import d0_to_e18_cycle e206_to_e482_bill e225_to_e226_exit e237_to_xx0_contact e27_to_e38_up e28_to_e28_merge e39_to_w48_pow
 e495_to_e498_short e53_to_e231_rear e558_to_e583_call.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3h24_row.
Import Znumtheory Zpow_facts lin3e93_sweep lin3e526_stop lin3e526_scan lin3e558_action lin3e288_reserve lin3e288_class lin3e297_saved lin3e274_return
 lin3e229_hit lin3e276_stop lin3e277_rows lin3e258_forecast lin3e257_budget lin3e257_gate lin3e271_full lin3e557_hit lin3e525_tick lin3e42_fast
 lin3e20_zone lin3e41_tow lin3e34_tr lin3e28_cert.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque hitValue hitY train_cost save.
Fixpoint carries d (ds:list ldat) (row:lst) (t:list lst) (r:Z) {struct ds} : Prop :=
 match row with
 | (rs,G,Some g,Some gf) =>
    G=sixGap (dP d) /\ fullRow d r rs g gf /\
    match ds,t with
    | [],[] => (5<=dP d)%nat /\ short_input (dP d) (lastPaid (dP d) r rs) g gf
    | e::es,z::zs => dP e=Pnx (dP d) /\ carries e es z zs (further (dP d) (lastPaid (dP d) r rs) g gf)
    | _,_ => False
    end
 | _ => False
 end.
Theorem carries_stops d ds row t r : carries d ds row t r -> stops d ds row t r.
Proof.
 revert d row t r. induction ds as [|e es IH];
 intros d [[[rs G] [g|]] [gf|]] t r;try contradiction.
 - intros (-> & F & L). pose proof F as ((_ & _ & Eq) & _).
   destruct t;[|contradiction]. cbn [stops]. split;[exact (row_charged _ _ _ _ _ F)|].
   cbn [brief last_test]. rewrite <-Eq. exact L.
 - intros (-> & F & L). pose proof F as ((_ & _ & Eq) & _).
   destruct t as [|z zs];[contradiction|]. destruct L as [E U].
   cbn [stops]. split;[exact (row_charged _ _ _ _ _ F)|]. split;[exact E|].
   replace (forecast d r (brief (rs,sixGap (dP d),Some g,Some gf)))
     with (further (dP d) (lastPaid (dP d) r rs) g gf);[exact (IH _ _ _ _ U)|].
   rewrite Eq. reflexivity.
Qed.
Lemma linear_quad P : (2<=P)%nat -> 16*Z.of_nat P+26<=4*4^Z.of_nat P.
Proof.
 induction P as [|P IH];[lia|]. intro H. destruct (Nat.eq_dec P 1) as [->|N];[cbn;lia|].
 specialize (IH ltac:(lia)). rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Theorem second_full e G a b c r rs :
 let P:=dP e in let d:=lastPaid P r rs in
 LvD e -> RegA P -> scanned e r rs -> rich P G -> 0<=a -> 0<=b -> 4*b<=4^Z.of_nat P -> 0<=c -> 4*c<=4^Z.of_nat P ->
 b<=d -> 4*d<=4^Z.of_nat P ->
 winC (2*S P+2) (dkc e) (djc e) (dkk e) (Z.to_N (hitY P b c d) mod 4^N.of_nat (S (djc e)))=true ->
 fullRow e r rs (train_cost P b c) (save P G a b) /\
 4*hitValue P d (Z.of_N (train_cost P b c))<=p4 (2*S P+2).
Proof.
 intros P d D R Sc Ri A B Bu C Cu O Du W.
 pose proof (max_width _ D) as M. fold P in M.
 assert (P2:(2<=P)%nat) by (destruct R as [[X _] _];lia).
 pose proof (linear_quad P P2) as Lq.
 assert (E:hitValue P d (Z.of_N (train_cost P b c))=hitY P b c d).
 { unfold P. rewrite (train_price e b c D B C). apply hit_closed. exact (proj1 R). }
 set (q:=4^Z.of_nat P) in *.
 assert (Y:hitY P b c d=q*(32+128*(d-b))-15*Z.of_nat P-26-b-4*c).
 { Local Transparent hitY. unfold hitY. reflexivity.
}
 assert (Y0:0<=hitY P b c d).
 { rewrite Y. assert (0<=q*(d-b)) by (apply Z.mul_nonneg_nonneg;lia). lia. }
 assert (Y1:4*hitY P b c d<=p4 (2*S P+2)).
 { rewrite Y,p4_eq. replace (Z.of_nat (2*S P+2)) with (Z.of_nat P+Z.of_nat P+4) by lia.
   rewrite !Z.pow_add_r by lia. fold q. change (4^4) with 256.
   assert (q*(4*d)<=q*q) by (apply Z.mul_le_mono_nonneg_l;lia).
   assert (0<=q*b) by (apply Z.mul_nonneg_nonneg;lia).
   assert (1*q<=q*q) by (apply Z.mul_le_mono_nonneg_r;lia). lia. }
 split;[|rewrite E;exact Y1].
 split;[exact Sc|]. split;[exact (cost_floor e b c D B C)|].
 assert (T:2*hitValue P d (Z.of_N (train_cost P b c))<=5*4^Z.of_nat (2*S P+2)).
 { rewrite E. rewrite p4_eq in Y1. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (2*S P+2)) ltac:(lia) ltac:(lia)). lia. }
 split;[|split].
 - unfold lands. cbv zeta. fold P. fold d. rewrite E. split;[exact Y0|]. split;[rewrite E in T;exact T|exact W].
 - exact (rich_gap P G a b R Ri A Bu).
 - fold P. apply (return_reserve P (dM e) d _ R M);[lia|exact T].
Qed.
Lemma short_last P G a b x g :
 RegA P -> 0<=a -> 0<=b -> 4*b<=4^Z.of_nat P ->
 4*hitValue P x (Z.of_N g)<=p4 (2*S P+2) -> 2*(Z.of_N G+4*a)<p4 (S (Pnx P)) ->
 short_input P x g (save P G a b).
Proof.
 intros R A B U H L. split;[exact H|].
 pose proof (proj2 (saved_bounds P G a b R A B U)). lia.
Qed.
End lin3h24_row.

Module lin3e742_ceiling.
Local Open Scope Z_scope.
Lemma power_cap p q t a j :
 0<=p -> 0<=q -> 0<=t -> 0<=a<=j ->
 4*p+12<=j -> 2*q<=j -> 2*t+2<=j ->
 5*(4^(2*p+6))^2+16*4^q+178*a+53+20*4^t+7936*16^q+6*q+20+3*4^(2*t+2)<=4^(j+10).
Proof.
 intros. assert (V:forall z,z<=j -> 4^z<=4^j) by (intros;apply Z.pow_le_mono_r;lia).
 assert (B:j<4^j) by (apply Z.pow_gt_lin_r;lia).
 rewrite <-Z.pow_mul_r by lia. replace (16^q) with (4^(2*q)) by (rewrite Z.pow_mul_r by lia;reflexivity).
 rewrite (Z.pow_add_r 4 j) by lia. change (4^10) with 1048576.
 pose proof (V ((2*p+6)*2) ltac:(lia)). pose proof (V q ltac:(lia)). pose proof (V t ltac:(lia)).
 pose proof (V (2*q) ltac:(lia)). pose proof (V (2*t+2) ltac:(lia)). lia.
Qed.
End lin3e742_ceiling.
