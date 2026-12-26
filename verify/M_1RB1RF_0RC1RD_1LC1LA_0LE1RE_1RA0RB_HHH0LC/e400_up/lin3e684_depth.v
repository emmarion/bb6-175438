From L3 Require lin3e209_supply lin3e20_zone lin3e212_short lin3e223_place lin3e359_end lin3e35_kap lin3e373_cost lin3e38_lvl lin3e41_tow lin3e476_step lin3e514_deficit lin3e521_scale lin3e565_seed lin3e573_guard lin3e584_plan lin3e584_row lin3e596_reserve lin3e681_scale.
From Coq Require Import Arith Lia ZArith NArith List.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e35_kap lin3e38_lvl lin3e41_tow lin3e209_supply lin3e212_short lin3e223_place lin3e359_end lin3e373_cost lin3e476_step lin3e514_deficit lin3e565_seed lin3e573_guard lin3e584_plan lin3e584_row lin3e596_reserve.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque P0K altitude lin3e597_height.contactHeight reserve_at.
From L3 Require Import lin3e521_scale lin3e681_scale.
Local Open Scope nat_scope.
Lemma price_at k z : dP (profile k z)=PL k (4+z).
Proof. reflexivity. Qed.
Lemma altitude_line k z :
 altitude k z+3*P0K k=2*PL k (4+z)+z+1.
Proof.
 induction z as [|z IH].
 - change (nextHeight k+3*P0K k=2*PL k 4+0+1).
   pose proof (jump_formula k) as J. fold (jump_at k) in J.
   destruct (reserve_prices k) as [A B].
   unfold next_size,end_size,tsize in J.
   unfold thirdSize,upstairs,upperP,Pnx,PK in A,B.
   cbn [PL]. unfold Pnx,PK. lia.
 - change (dvHeight (dP (profile k z)) (altitude k z)+3*P0K k=2*PL k (4+S z)+S z+1).
   rewrite successive_height,price_at,(Nat.add_succ_r 4 z),show_PL. unfold Pnx. lia.
Qed.
Lemma compare_scales k i : 7<=k ->
 2*PL (S k) i+100<=4*PL k (S i).
Proof.
 intro H. induction i as [|i IH].
 - cbn [PL]. unfold Pnx,PK. rewrite next_scale by lia.
   pose proof (scale_large k H). lia.
 - rewrite (show_PL (S k) i),(show_PL k (S i)). unfold Pnx. lia.
Qed.
Lemma leaf_scale k : leafAt k=S (Pnx (PL k (S (4+(k-7))))).
Proof. reflexivity. Qed.
Theorem depth_margin k : 8<=k ->
 altitude (S k) (k-7)+100<=leafAt k.
Proof.
 intro H. pose proof (altitude_line (S k) (k-7)).
 pose proof (compare_scales k (4+(k-7)) ltac:(lia)).
 assert (G:k<=P0K (S k)).
 { clear -H. induction H as [|k H IH].
   - pose proof (scale_large 9 ltac:(lia)). lia.
   - rewrite (next_scale (S k)) by lia. lia. }
 rewrite leaf_scale. unfold Pnx. lia.
Qed.
