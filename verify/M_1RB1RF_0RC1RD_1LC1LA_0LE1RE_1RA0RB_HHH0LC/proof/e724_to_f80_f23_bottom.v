(* 3 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import b2_to_e25_far2 e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e131_to_f44_vnil e17_to_f74_low
 e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e229_to_e302_slope e229_to_e549_four e232_to_e493_land e246_to_i25_sizes e259_to_i38_budget
 e26_to_e485_digits e27_to_e28_merge e30_to_e40_chk e343_to_e695_law e39_to_e523_paid e39_to_w08_pow e445_to_i49_final e448_to_f23_slots
 e491_to_e706_join e499_to_e512_hit e51_to_e111_item e547_to_h17_limit e650_to_xv4_visit e687_to_x04_spent e708_to_x04_series e713_to_e722_cap
 e714_to_x04_gap e77_to_perf_ta e84_to_e714_step f14_to_v16_word.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e724_origin.
Import List lin3e20_zone lin3e35_kap lin3e42_fast lin3e223_place lin3e257_div lin3e271_full lin3e722_price lin3e27_geo lin3e38_k2 lin3e39_link
 lin3e259_index lin3e504_hist lin3e530_ledger lin3e548_cut lin3e549_four lin3e549_bounds lin3e549_second lin3e724_tok.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lam2 kap2K lin3h15_e504_hist.due lin3h15_e505_pay.exitPay token train_cost.
Lemma preceding k C v j :
 6<=k -> lin3e548_cut.firstOver k C -> 2<=v -> v<C -> j=markerAt 2 v ->
 earlyPrice (upperP k) (passAt lam2 (kap2K k) (due k 0) v j).
Proof.
 intros K F L U ->. unfold passAt. rewrite starting_at by lia.
 exact (earlier k C v K F L U).
Qed.
Local Transparent lam2.
Lemma lam2_min : (2<=lam2)%Z.
Proof. unfold lam2;lia. Qed.
Local Opaque lam2.
Theorem return_price k C u :
 6<=k -> lin3e548_cut.firstOver k C -> 4*u+7<C ->
 richToken (upperP k) (normalGap k u).
Proof.
 intros K F V. set (q:=4*u+3). set (j:=2*u+1).
 destruct (cycle_payments lam2 (kap2K k) (due k 0) lam2_min
   q j ltac:(unfold q,j;lia)) as (_ & B & D & X & _).
 set (v:=passAt lam2 (kap2K k) (due k 0) q j) in *.
 change (richToken (upperP k)
   (token (upperP k) (rdG lam2 (kap2K k) v)
     (train_cost (upperP k) (rbG lam2 (kap2K k) v) (rcG lam2 (kap2K k) v))-2)).
 rewrite <-B,<-D,<-X. apply returned_band.
 - exact (regA_PL k 1 ltac:(lia)).
 - apply Nat.mod_divide;[lia|]. exists (PK k+2). unfold upperP,Pnx. lia.
 - eapply preceding;[exact K|exact F|unfold q;lia|unfold q;lia|].
   unfold markerAt. rewrite Nat.sub_diag,Nat.add_0_l. apply Nat.div_unique with (r:=0);unfold q,j;lia.
 - eapply preceding;[exact K|exact F|unfold q;lia|unfold q;lia|].
   unfold markerAt. rewrite Nat.sub_diag,Nat.add_0_l. apply Nat.div_unique with (r:=1);unfold q,j;lia.
 - eapply preceding;[exact K|exact F|unfold q;lia|unfold q;lia|].
   unfold markerAt. rewrite Nat.sub_diag,Nat.add_0_l. apply Nat.div_unique with (r:=0);unfold q,j;lia.
Qed.
End lin3e724_origin.

Module lin3f23_bottom.
Import lin3b2_rle lin3e0_fastphi lin3e9_unit lin3e20_zone lin3e35_kap lin3e38_lvl lin3e105_skel lin3e111_marg lin3e223_place lin3e707_cost
 lin3e714_train lin3e548_cut lin3e668_law lin3e557_fields lin3e27_merge lin3e35_hcr lin3e42_fast lin3e123_chk lin3e51_wakef lin3e51_vbf lin3e17_ret
 lin3e77_real lin3e722_cap lin3e722_gap lin3e722_price lin3e723_word lin3e723_intro lin3e724_save lin3e724_origin lin3e731_render lin3e136_foldv
 lin3f23_slots lin3e93_sweep.
Local Opaque lin3e27_geo.lam2 lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker p4 BQ.
Lemma square_scale P :
 p4 (2*P+1)=(4*(p4 P*p4 P))%Z /\ p4 (2*P+4)=(256*(p4 P*p4 P))%Z /\ p4 (2*P+3)=(64*(p4 P*p4 P))%Z.
Proof.
 replace (2*P+4) with (S (S (S (2*P+1)))) by lia. replace (2*P+3) with (S (S (2*P+1))) by lia.
 rewrite !p4S'. replace (2*P+1) with (S (P+P)) by lia. rewrite p4S',!p4_eq,Nat2Z.inj_add,Z.pow_add_r by lia.
 lia.
Qed.
Lemma gap_large P b q :
 RegA P -> P mod 4=0 -> 128<=P -> earlyPrice P b -> q<=limit (2*P+1) ->
 let G:=Z.to_N ((128*4^Z.of_nat P+1)*b+OGc (S P) (KR P) true) in
 (BQ q<=Z.of_N G<=64*p4 (2*P+4))%Z /\ rN G=1.
Proof.
 intros R D L (B0 & B1 & B2) Q G.
 pose proof (og_full P R) as O. pose proof (og_digit P R D) as E. cbv zeta in O.
 pose proof (small_cost (2*P+1) q ltac:(lia) Q) as C.
 destruct (square_scale P) as (S1 & S4 & _). rewrite S1 in C. rewrite S4.
 pose proof (big_price P L) as Bp. rewrite p4_eq in *.
 set (A:=(4^Z.of_nat P)%Z) in *. set (O1:=OGc (S P) (KR P) true) in *.
 assert (J:(0<=(128*A+1)*b+O1)%Z) by (clear - A B0 B2 Bp E O O1;nia).
 unfold G. split.
 - rewrite (Z2N.id _ J). split;[(clear - A B0 B2 Bp C E O O1;nia)|(clear - A B0 B1 B2 Bp E G J L O O1;nia)].
 - apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod,(Z2N.id _ J). change (Z.of_N 4) with 4%Z.
   assert (A4:exists a,A=(4*a)%Z).
   { unfold A. destruct P as [|P'];[(clear - L;lia)|]. exists (4^Z.of_nat P')%Z.
     rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. }
   destruct A4 as [a A4].
   pose proof (Z.div_mod b 4 ltac:(lia)) as Db. pose proof (Z.div_mod O1 4 ltac:(lia)) as Do.
   replace ((128*A+1)*b+O1)%Z with (1+(128*a*b+b/4+O1/4+1)*4)%Z by (clear - A A4 B0 B2 Bp E L O O1;lia).
   rewrite Z_mod_plus_full. reflexivity.
Qed.
Lemma merged_word P g q :
 let p:=2*P+3 in
 RegA P -> 128<=P -> priceB P g -> residueB P g=3 -> q<=limit (2*P+1) ->
 bchk p g=true /\ (BQ q<=Z.of_N (g-bneed p)<=64*p4 (Pnx P))%Z /\ rN (g-bneed p)=3.
Proof.
 intros p R L Pr Rs Q.
 pose proof (small_cost (2*P+1) q ltac:(lia) Q) as C.
 destruct (square_scale P) as (S1 & S4 & S3). rewrite S1 in C.
 pose proof (paid_space P L) as Sp. pose proof (big_price P L) as Bp.
 pose proof (pow4_L p) as E1. rewrite <-p4_eq in E1.
 replace (S p) with (2*P+4) in E1 by (unfold p;lia). rewrite S4 in E1.
 pose proof (pow4_L (p-1)) as E2. rewrite <-p4_eq in E2.
 replace (S (p-1)) with (2*P+3) in E2 by (unfold p;lia). rewrite S3 in E2.
 pose proof (bneed_Z p) as N1. pose proof (bneedV_Z p ltac:(unfold p;lia)) as N2.
 rewrite LpF_eq in N1,N2.
 unfold priceB,frozenCost in Pr. fold p in Pr.
 unfold residueB,frozenCost in Rs. fold p in Rs.
 set (T:=(p4 P*p4 P)%Z) in *. assert (T0:(4096<=T)%Z) by (unfold T;nia).
 assert (Le:(bneed p<=g)%N) by lia.
 split;[|split].
 - unfold p in *. unfold bchk. rewrite (child_length _ (proj1 (proj2 R))).
   rewrite Nat.eqb_refl,(proj2 (Nat.leb_le 1 (2*P+3)) ltac:(lia)),(proj2 (N.leb_le _ _) Le). reflexivity.
 - lia.
 - unfold rN in *.
   assert (Eq:(g-bneedV p=(g-bneed p)+2*(lin3b1_jump.LpN p-lin3b1_jump.LpN (p-1))*4)%N) by lia.
   rewrite Eq,N.Div0.mod_add in Rs. exact Rs.
Qed.
Lemma frozen_rear P g T :
 den (runsB P (Some g) T) 0inf=itemV (Bword P g) (den T 0inf).
Proof.
 unfold runsB. rewrite sRuns_den.
 replace (PEof P) with (S (2*P+3)) by (unfold PEof;lia). rewrite WOv_fzB by lia.
 unfold Bword,asItem. cbn. reflexivity.
Qed.
Local Opaque lin3h15_e505_pay.exitPay lin3e549_second.normalGap OGc KR finalCall rootAge lin3e288_reserve.save.
Lemma second_facts k C q :
 let u:=S (finalCall C) in let P:=upperP k in
 7<=k -> lin3e548_cut.firstOver k C -> 12<=C -> C mod 4=2 -> q<=limit (2*P+1) ->
 RegA P /\ 128<=P /\
 (BQ q<=Z.of_N (largeGap k u)<=64*p4 (2*P+4))%Z /\ rN (largeGap k u)=1 /\
 priceB P (lin3e720_law.merged k u) /\ residueB P (lin3e720_law.merged k u)=3.
Proof.
 intros u P K F L12 H Q.
 assert (R:RegA P) by exact (regA_PL k 1 ltac:(lia)).
 assert (D:P mod 4=0).
 { apply Nat.Lcm0.mod_divide. exists (PK k+2). unfold P,upperP,Pnx. lia. }
 assert (L:128<=P) by (pose proof (proj1 (regPL k 1 ltac:(lia))) as F1;change (976<=P) in F1;lia).
 destruct (two_prices k C K F L12 H) as (Xa & Yb).
 destruct (second_dates C L12 H) as (D2 & CE).
 assert (V:4*u+7<C).
 { clear -CE.
Local Transparent rootAge.
unfold rootAge in CE.
Local Opaque rootAge.
fold u in CE. lia. }
 pose proof (return_price k C u (PeanoNat.Nat.lt_le_incl _ _ K) F V) as Rich.
 split;[exact R|]. split;[exact L|].
 destruct (gap_large P _ q R D L Yb Q) as (Gb & Gr).
 split;[exact Gb|]. split;[exact Gr|].
 exact (saved_price P _ _ _ R D Xa Yb Rich).
Qed.
Local Opaque largeGap lin3e720_law.merged lin3e720_land.slots.
End lin3f23_bottom.

Module lin3f80_f23_bottom.
Import lin3b2_rle lin3e20_zone lin3e223_place lin3e714_reserve lin3e714_train lin3e716_fields lin3e671_law lin3e668_law lin3e786_fields
 lin3e786_switch lin3e136_foldv lin3e131_foldw lin3f10_guard lin3f23_slots lin3f23_read lin3e93_sweep lin3f23_bottom.
Local Opaque lin3e27_geo.lam2 rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker p4 lin3e111_marg.BQ lin3h15_e505_pay.exitPay
 lin3e549_second.normalGap lin3e27_merge.OGc lin3e9_unit.KR finalCall lin3e557_fields.rootAge lin3e288_reserve.save largeGap lin3e720_law.merged
 lin3e720_land.slots secondOut.
Theorem second_bottom r X k U q s :
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let p:=2*P+3 in
 rOK r -> rOK (r+2) -> (0<=X)%Z -> 7<=k -> 12<=C -> C mod 4=2 ->
 Z.to_nat (r-536870911)+(2*P+39)<=q -> q+p+1<=limit (2*P+1) ->
 margin r X KE 0 q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  margin (r+2) (p4 (Pnx P)) K1 1 (q+p+3) 3 e /\
  den (rootBottom k U) 0inf=obj (den (secondOut k C U) 0inf).
Proof.
 intros C P p R0 R2 X0 K L12 H Q Lim A.
 set (u:=S (finalCall C)).
 pose proof (lin3e671_law.root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as F. fold C in F.
 assert (Q1:q<=limit (2*P+1)) by (unfold p in Lim;lia).
 assert (Q2:S q+p<=limit (2*P+1)) by (unfold p in *;lia).
 destruct (second_facts k C q K F L12 H Q1) as (R & L & Gb & Gr & Pr & Rs).
 fold u P in Gb,Gr,Pr,Rs.
 destruct (merged_word P _ (S q+p) R L Pr Rs Q2) as (Chk & Gp & Rn).
 fold p in Chk,Gp,Rn.
 destruct (large_word r X P q s _ _ R0 R2 X0 L Q Lim Gb Gr Chk Gp A) as (a & e & Mk & It & End).
 fold p in End. rewrite Rn in End.
 assert (Mk':vitemV s (VW (WM (largeGap k u)))=Some a) by exact Mk.
 do 2 eexists. exists e.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.vitemVC_okL _ _ _ Mk') (lin3f79_base.vitemVC_okL _ _ _ It))|].
 split;[exact End|].
 unfold rootBottom. cbv zeta. fold C. rewrite (second_phase k C ltac:(lia) L12 H). fold u.
 unfold originalRear. fold P. cbn [runsA]. rewrite trailRuns_den,frozen_rear. reflexivity.
Qed.
End lin3f80_f23_bottom.
