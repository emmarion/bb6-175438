From L3 Require lin3e238_poly lin3e238_range lin3e27_geo lin3e35_kap lin3e38_k2 lin3e39_inst lin3e39_link lin3e40_l3 lin3e41_fin lin3e504_age lin3e504_hist lin3e511_rem lin3e511_scale lin3e512_range lin3e516_digit lin3e516_order lin3e516_origin lin3e554_source lin3e555_age lin3e555_class lin3e596_base lin3e83_law lin3e92_crossz lin3e93_sweep lin3e9_inv.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e27_geo lin3e35_kap lin3e38_k2 lin3e39_inst lin3e40_l3 lin3e41_fin lin3e83_law lin3e92_crossz lin3e238_poly lin3e238_range lin3e504_hist lin3e504_age lin3e511_scale lin3e511_rem lin3e512_range lin3e516_order lin3e516_origin lin3e516_digit lin3e554_source lin3e555_age lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque kap2K lam3 kap3K aged due lin3e237_amount.budget3.
From L3 Require Import lin3e9_inv lin3e39_link lin3e555_class lin3e596_base lin3e93_sweep.
Local Open Scope Z_scope.
Lemma root_digit ka : (6<=ka)%nat -> odd_at 25 (15*vL lam2 (kap2K ka) (due ka 0)).
Proof.
 intro K.
 assert (W:(2*26<=P0K ka)%nat).
 { pose proof (pK_big ka ltac:(lia)). unfold pK in *. lia. }
 destruct (pay_base ka 0 26 ltac:(lia) W) as (a & X).
 destruct (fee_mod ka 26 ltac:(lia) W) as (b & Y).
 assert (Z:exists t,comp ka 0 0=p4 25*(1+2*t)).
 { unfold comp. change (weight 0 0) with (273537564925*1479*1021^3*p4 25).
   set (m:=273537564925*1479*1021^3).
   exists ((87*m-1)/2+15*m*p4 ka).
   change ((87*m-1)/2) with 18730597595172823444235512.
   unfold m. ring. }
 destruct Z as [t T]. rewrite T in X.
 change (p4 26) with (4*p4 25) in X,Y.
 change (p4 25) with 1125899906842624 in X,Y.
 exists (-(lam2-1)*t-lam2/2+2*((lam2-1)*a+b)).
 unfold vL,lam2 in *. change (p4 25) with 1125899906842624. lia.
Qed.
Lemma root_date_digit ka d : (6<=ka)%nat ->
 odd_at (25+8*d) (15*vL lam2 (kap2K ka) (due ka d)).
Proof.
 intro K. induction d as [|d IH];[exact (root_digit ka K)|].
 replace (25+8*S d)%nat with (8+(25+8*d))%nat by lia.
 rewrite due_step by lia.
 change (lam2*due ka d+kap2K ka) with (scG lam2 (kap2K ka) (due ka d)).
 rewrite vL_scG. rewrite (Z.mul_comm lam2),Z.mul_assoc,Z.mul_comm.
 apply odd_times;[exists 521220;reflexivity|exact IH].
Qed.
Lemma root_anchor_digit ka d : (6<=ka)%nat ->
 odd_at (25+8*d) (15*vL lam2 (kap2K ka) (anchor ka d)).
Proof.
 intro K. unfold anchor. generalize (d-1)%nat. intro j.
 induction j as [|j IH].
 - exact (root_date_digit ka d K).
 - rewrite age_more,age_law. rewrite (Z.mul_comm (muL lam2)),Z.mul_assoc,Z.mul_comm.
   apply odd_unit;[exists 136634826750;reflexivity|exact IH].
Qed.
Lemma initial_digit ka t :
 (6<=ka)%nat -> odd_at (41+16*t) (15*vL lam3 (kap3K ka) (ageBase ka t)).
Proof.
 intro K. induction t as [|t IH].
 - change (ageBase ka 0) with (initialUpper ka).
   rewrite exact_initial,triple_factor by lia.
   rewrite (Z.mul_comm (weight3*_)),Z.mul_assoc,Z.mul_comm.
   exact (odd_unit _ _ _ (factor_odd _) (root_anchor_digit ka 2 K)).
 - change (ageBase ka (S t)) with (scG lam3 (kap3K ka) (ageBase ka t)).
   rewrite vL_scG. replace (41+16*S t)%nat with (16+(41+16*t))%nat by lia.
   rewrite (Z.mul_comm lam3),Z.mul_assoc,Z.mul_comm.
   exact (odd_times _ _ _ _ upper_ticks IH).
Qed.
Lemma regular_digit ka t j :
 (6<=ka)%nat -> odd_at (41+16*t) (15*vL lam3 (kap3K ka) (ageValue ka t j)).
Proof.
 intro K. induction j as [|j IH];[exact (initial_digit ka t K)|].
 change (ageValue ka t (S j)) with (reG lam3 (kap3K ka) (ageValue ka t j)).
 rewrite vL_reG. rewrite (Z.mul_comm (muL lam3)),Z.mul_assoc,Z.mul_comm.
 exact (odd_unit _ _ _ upper_ages IH).
Qed.
Theorem regular_class_iff ka t j :
 (6<=ka)%nat ->
 (ageValue ka t j mod mZ (ka+7)=c3h ka <-> (ka<=33+16*t)%nat).
Proof.
 intro K. unfold c3h,c3K.
 rewrite (class_divides (ka+7) lam3 (kap3K ka) (c3z ka) _ (hres3_K ka (ka+7) ltac:(lia)
   ltac:(pose proof (Hj9 ka ltac:(lia));lia)) multiplier_coprime).
 unfold mZ. rewrite <-p4_eq,(odd_width _ _ _ (regular_digit ka t j K)). lia.
Qed.
