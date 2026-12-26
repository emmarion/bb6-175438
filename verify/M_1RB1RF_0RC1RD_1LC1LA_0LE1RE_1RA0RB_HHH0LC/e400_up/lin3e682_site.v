From L3 Require lin3e41_fin lin3e437_six lin3e584_row lin3e617_path lin3e626_clock lin3e639_end lin3e639_limit lin3e642_call lin3e643_bridge lin3e653_find lin3e653_site lin3e682_model.
From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e41_fin lin3e653_find.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_lvl.PL lin3e35_kap.PK lin3e35_kap.P0K lin3e83_law.Yq lin3e83_law.Bq lin3e224_class.magnify lin3e27_geo.muL lin3e39_inst.lamT lin3e39_inst.kapT lin3e530_ledger.passAt lin3e302_pure.factor lin3e555_order.gainAt.
From L3 Require Import lin3e682_model lin3e437_six lin3e584_row lin3e653_site.
Local Open Scope nat_scope.
Local Opaque lin3e554_source.initialUpper lin3e566_law.thirdValue lin3e584_plan.amount profile lin3e634_seed.next_input secondD limitAt lostAt.
Definition readingSite s := (tier s,age s,marker s,date s).
Local Transparent limitAt lostAt secondD profile.
Lemma point_initial k r u :
 point k 1 r u=readingSite (Site 1 (secondD k) r u).
Proof. reflexivity. Qed.
Lemma point_third k r u :
 point k 2 r u=readingSite (Site 2 (d4K k 0 0 0) r u).
Proof. reflexivity. Qed.
Lemma point_above k z r u :
 point k (3+z) r u=readingSite (Site (3+z) (profile k z) r u).
Proof. reflexivity. Qed.
Lemma age_initial k r :
 dueAge k 1 r=limitAt (secondD k) r.
Proof. reflexivity. Qed.
Lemma age_third k r :
 dueAge k 2 r=limitAt (d4K k 0 0 0) r.
Proof. reflexivity. Qed.
Lemma age_above k z r :
 dueAge k (3+z) r=limitAt (profile k z) r.
Proof. reflexivity. Qed.
From L3 Require Import lin3e617_path lin3e626_clock lin3e639_limit lin3e639_end lin3e642_call lin3e643_bridge.
Local Open Scope nat_scope.
Local Opaque frameRows.
Lemma initial_time k : 7<=k ->
 allowance1 k=lin3e639_end.atDepth (frameRows k) (k-7) 11.
Proof.
 intro K. unfold allowance1. destruct (Nat.eqb_spec k 7) as [->|N].
 - pose proof (caller_clock (frameRows 7) 11) as E. rewrite frame_len in E. change (clockAt (frameRows 7) 11+3=896) in E.
   change (893=clockAt (frameRows 7) 11). lia.
 - replace (k-7) with (S (k-8)) by lia. cbn [lin3e639_end.atDepth].
   pose proof (need_exact (frameRows k) (k-8) 11 (frame_len k)) as U.
   change (256*(4^(k-8)*14)-131=need (frameRows k) (k-8) 11).
   exact (eq_trans (f_equal (fun n=>n-131) (eq_sym U)) (Nat.add_sub _ _)).
Qed.
