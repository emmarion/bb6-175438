From L3 Require lin3e20_zone lin3e223_place lin3e35_kap lin3e38_lvl lin3e39_inst lin3e39_ncfz lin3e40_lvg lin3e40_reg lin3e40_w4 lin3e40_x lin3e481_width lin3e508_dist lin3e510_size lin3e511_price lin3e511_scale lin3e514_deficit lin3e516_credit lin3e522_width lin3e538_merge lin3e538_size lin3e538_unit lin3e538_value lin3e567_amount lin3e567_class lin3e567_pair lin3e567_residue lin3e567_size lin3e83_law lin3e92_crossz lin3e93_sweep lin3e9_inv.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e35_kap lin3e508_dist lin3e510_size lin3e511_scale lin3e83_law lin3e92_crossz lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e9_inv lin3e20_zone lin3e223_place lin3e481_width lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e511_price lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e522_width lin3e516_credit lin3e514_deficit lin3e92_crossz lin3e83_law lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e522_turn.stretched.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e522_origin.highAge lin3e229_hit.hitY.
From Coq Require Import Znumtheory.
From L3 Require Import lin3e538_size lin3e39_inst lin3e40_w4 lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4 lin3e252_range.lift4 lam3 kap3K lin3e252_poly.weight4 lamT kapT.
From L3 Require Import lin3e567_pair lin3e567_class lin3e567_size lin3e567_residue lin3e567_amount lin3e39_ncfz lin3e40_x lin3e538_unit lin3e538_merge lin3e538_value lin3e40_lvg lin3e40_reg lin3e38_lvl lin3e93_sweep.
Local Open Scope Z_scope.
Theorem walk_ready ka a b j :
 let d:=(2+2*a)%nat in
 (8<=d /\ b<=d /\ 4*j<=d)%nat -> (60<=ka)%nat -> (localSpan d<=ka)%nat ->
 let h:=(ka+walkWidth d b j-1)%nat in
 LvG ucb3 (Pnx (upstairs ka)) h (diagonalAge ka a b j mod mZ h)
  (lamT 2) (kapT ka 2) (lo4K ka) (M4K ka) false h (D04K ka).
Proof.
 intros d R K D h. set (P:=Pnx (upstairs ka)).
 assert (U:(5<=h /\ 2*S h<=P0K ka /\ 2*h+h+2<=P)%nat).
 { pose proof (pK_big ka ltac:(lia)). unfold h,walkWidth,width4,ageWidth,reach_width,widthR,spanT,localSpan,lin3e83_law.pK,P,upstairs,upperP,Pnx,PK in *. lia. }
 assert (G:(4*N.of_nat (2*P+1)+7<=4^N.of_nat h)%N).
 { pose proof (upper_level ka ltac:(lia)).
   pose proof (quad_le (ka+8) h ltac:(unfold h,walkWidth,width4,ageWidth,reach_width,widthR;lia)) as V.
   rewrite quad_plus in V. change (p4 8) with 65536 in V.
   pose proof (quad_pos ka). rewrite <-(radix_Z h) in V. unfold P,upstairs,Pnx. lia. }
 destruct (walk_amount ka d b j R K D) as (x & A & X & F & O). fold h in X,O.
 assert (B:(4*x+20<4^N.of_nat h)%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_add,N2Z.inj_mul,radix_Z. exact X. }
 rewrite (walk_residue ka a b j h x K ltac:(lia) A). unfold baseShift.
 destruct (clsX_D ucb3 (or_introl eq_refl)) as [HC HD].
 refine (lvg_PL ucb3 ka 3 h ((-3*Z.of_nat P-9-Z.of_N x) mod mZ h)
   (lamT 2) (kapT ka 2) false h ltac:(lia) (lamT_ge 2) HC HD _ _).
 - change (PL ka 3) with P. apply (next_landing P h _ x ltac:(lia) G);try assumption.
   + rewrite mod_mZ_4. pose proof (N.div_mod x 16 ltac:(lia)) as L. rewrite F in L.
     unfold P,upstairs,Pnx. clear - L. rewrite Z.mod_eq by lia.
     generalize (upperP ka). intro n. lia.
   + exact (top_value ka h x ltac:(lia) ltac:(fold P;lia) X).
   + clear - B. lia.
 - change (PL ka 3) with P. change (12*Z.of_nat P+16) with (D04K ka).
   unfold P. rewrite (top_debit ka h x X). exact (next_merge P h h x ltac:(lia) ltac:(lia) G B F O).
Qed.
